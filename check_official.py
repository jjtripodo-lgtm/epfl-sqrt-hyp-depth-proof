#!/usr/bin/env python3
"""Prove that the official EPFL netlists arithmetic/sqrt.blif and arithmetic/hyp.blif compute
     sqrt: floor(sqrt(a))                       hyp: floor(sqrt((a^2+b^2) mod 2^256))
for every input.   usage: check_official.py sqrt|hyp OFFICIAL.blif [solver]     needs python-sat (pip install python-sat)

Method
 1. hyp only.  The sum bits N_c are rewritten into input products by exact integer identities.  A full or half adder with sum s and carry
    m satisfies x+y+z = s+2m; edge cells that the original tool simplified are handled by exact multilinear polynomials of small windows.
    The weighted sum of the N_c must collapse to exactly the partial products of a^2+b^2 (mod 2^256).
 2. The remaining logic is compared with a restoring square root, one row per output bit, by SAT sweeping: internal signals are proved
    equal in topological order and every proved equality is used for the next.  In hyp the bits N_4.. are free variables here, so this step
    assumes nothing about how they were made.
 Simulation is only used to guess which signals might be equal.  A wrong guess can make the proof fail, never succeed.

Restoring square root, q=0,R=0; for j=Q-1..0:  X=4R+(N>>2j&3), Y=4q+1; if X>=Y: R=X-Y, q=2q+1 else R=X, q=2q.
 Invariant q^2+R = N>>2j and 0<=R<=2q: if X>=Y then R'=X-4q-1 <= (8q+3)-4q-1 = 2(2q+1); otherwise R'=X <= 4q = 2(2q).
 So R' fits in len(q')+1 bits and the higher multiplexer outputs are 0.  Those zeros are the only facts given to the solver as axioms."""
import random,sys,time
from collections import defaultdict,deque
from functools import lru_cache
from math import isqrt
sys.setrecursionlimit(10**6); T0=time.time()
def say(*a): print('[%4ds]'%(time.time()-T0),*a); sys.stdout.flush()
def req(c,m):
    if not c: raise SystemExit('PROOF CHECK FAILED: '+m)
# ------------------------------------------------------------------ netlist: fan-in list and truth table per gate
def cover(cubes,k):
    on=0; pol=None
    for q in cubes:
        z=q.split(); a,b=(z[0],z[1]) if k else ('',z[0]); req(len(z)==(2 if k else 1) and len(a)==k and set(a)<=set('01-') and b in ('0','1') and pol in (None,b),'cover'); pol=b
        for m in range(1<<k):
            if all(ch=='-' or int(ch)==(m>>i&1) for i,ch in enumerate(a)): on|=1<<m
    return on if pol!='0' else on^((1<<(1<<k))-1)
def read(fn):
    ins=[];outs=[];g={};cur=None;models=0;ended=False
    raw=open(fn,'rb').read(); req(not raw.translate(None,b'\n'+bytes(range(32,127))),'only line feeds, spaces and printable ASCII are allowed')
    for s in raw.decode('ascii').replace('\\\n',' ').split('\n'):
        s=s.split('#')[0].strip()
        if not s: continue
        w=s.split(); req(not ended and (models==1 or w[0]=='.model'),'model structure')
        if w[0]=='.inputs': ins+=w[1:];cur=None
        elif w[0]=='.outputs': outs+=w[1:];cur=None
        elif w[0]=='.names': req(w[-1] not in g and w[-1] not in ins,'net driven twice'); cur=[];g[w[-1]]=(w[1:-1],cur)
        elif w[0]=='.model': models+=1; req(models==1,'more than one model'); cur=None
        elif w[0][0]=='.': req(w==['.end'],'unsupported '+w[0]); ended=True; cur=None
        else: req(cur is not None,'cover outside .names'); cur.append(s)
    req(ended and len(set(ins))==len(ins) and len(set(outs))==len(outs) and not set(ins)&set(g),'model structure')
    G={x:(tuple(f),cover(tuple(c),len(f))) for x,(f,c) in g.items()}; lev={x:0 for x in ins}; order=[]
    for r in outs:
        st=[r]; on=set()
        while st:
            x=st[-1]
            if x in lev: st.pop(); on.discard(x); continue
            req(x in G,'undriven '+x); need=[y for y in G[x][0] if y not in lev]
            if need: req(x not in on,'cycle'); on.add(x); st+=need; continue
            lev[x]=1+max([lev[y] for y in G[x][0]],default=0); order.append(x); st.pop()
    return ins,outs,G,lev,order
def word(t,a,F):
    """evaluate truth table t on bit-parallel words a"""
    r=0
    for m in range(1<<len(a)):
        if t>>m&1:
            k=F
            for i,y in enumerate(a): k&=y if m>>i&1 else F&~y
            r|=k
    return r
def columns(xs,n): return [int(''.join('1' if y>>b&1 else '0' for y in reversed(xs)),2) for b in range(n)]
def simulate(G,order,vals,F):
    for x in order: f,t=G[x]; vals[x]=word(t,[vals[y] for y in f],F)
    return vals
# ------------------------------------------------------------------ restoring square root as a small netlist
OPS={'xor3':(3,lambda a,b,c:a^b^c),'bor':(3,lambda x,y,b:((1^x)&y)|((1^x)&b)|(y&b)),'mux':(3,lambda q,d,x:d if q else x),'not':(1,lambda a:1^a),'zero':(0,lambda:0),'one':(0,lambda:1),'and':(2,lambda a,b:a&b)}
OTT={o:sum(1<<m for m in range(1<<k) if f(*[m>>i&1 for i in range(k)])) for o,(k,f) in OPS.items()}
class Spec:
    def __init__(s): s.op=[]; s.h={}
    def n(s,*k):
        if k not in s.h: s.h[k]=len(s.op); s.op.append(k)
        return s.h[k]
    def sim(s,inp,F):
        v=[]
        for k in s.op: v.append(inp[k[1]] if k[0]=='in' else word(OTT[k[0]],[v[y] for y in k[1:]],F))
        return v
def restoring(S,N,Q):
    c0=S.n('zero');c1=S.n('one');R=[];q=[];zero=set()
    for j in range(Q-1,-1,-1):
        X=[N[2*j],N[2*j+1]]+R; Y=[c1,c0]+q[::-1]; n=max(len(X),len(Y)); X+=[c0]*(n-len(X)); Y+=[c0]*(n-len(Y)); b=c0; D=[]
        for x,y in zip(X,Y): D.append(S.n('xor3',x,y,b)); b=S.n('bor',x,y,b)
        qj=S.n('not',b); q.append(qj); M=[S.n('mux',qj,d,x) for d,x in zip(D,X)]; w=len(q)+1; R=M[:w]; zero|=set(M[w:])
    return q[::-1],zero
def selftest():
    for Q in range(1,8):
        S=Spec(); N=[S.n('in',i) for i in range(2*Q)]; q,zero=restoring(S,N,Q); W=1<<2*Q; F=(1<<W)-1; v=S.sim(dict(enumerate(columns(range(W),2*Q))),F)
        req([v[x] for x in q]==columns([isqrt(x) for x in range(W)],Q) and all(v[z]==0 for z in zero),'specification self-test')
    say('restoring square root and its zero bits: exhaustive for 2..14 input bits')
# ------------------------------------------------------------------ SAT sweeping
def sweep(S,G,order,free,known,zero,sv,iv,F,targets,solver):
    from pysat.solvers import Solver
    sol=Solver(name=solver); nv=[0]; lit={}; sp={}
    def new(): nv[0]+=1; return nv[0]
    def gate(v,a,t):
        k=len(a)
        # all prime-like clauses: every partial assignment of the inputs that forces the output
        for care in range(1<<k):
            for m in range(1<<k):
                if m&~care: continue
                r={t>>x&1 for x in range(1<<k) if x&care==m}
                if len(r)==1:
                    if any(len({t>>x&1 for x in range(1<<k) if x&(care^(1<<i))==m&~(1<<i)})==1 for i in range(k) if care>>i&1): continue
                    sol.add_clause([(-a[i] if m>>i&1 else a[i]) for i in range(k) if care>>i&1]+[v if r.pop() else -v])
    for x in free: lit[x]=new()
    for x in order: lit[x]=new(); gate(lit[x],[lit[y] for y in G[x][0]],G[x][1])
    for n,(x,p) in known.items(): sp[n]=lit[x]*p
    def equal(a,b,budget):
        for y,z in ((a,-b),(-a,b)):
            if budget: sol.conf_budget(budget); r=sol.solve_limited(assumptions=[y,z])
            else: r=sol.solve(assumptions=[y,z])
            if r is None: return None
            if r: return False
        sol.add_clause([-a,b]); sol.add_clause([a,-b]); return True
    by=defaultdict(list)
    for x in list(free)+order: by[iv[x]].append((x,1)); by[F&~iv[x]].append((x,-1))
    proved=0; open_=0; rep={}
    for n,k in enumerate(S.op):
        if n in sp: continue
        req(k[0]!='in','unmapped input'); sp[n]=new(); gate(sp[n],[sp[y] for y in k[1:]],OTT[k[0]])
        if n in zero: sol.add_clause([-sp[n]]); continue
        budget=300 if k[0]=='xor3' else 3000; key=min(sv[n],F&~sv[n])
        if key in rep and equal(sp[n],sp[rep[key]]*(1 if sv[n]==sv[rep[key]] else -1),budget): proved+=1; continue
        rep.setdefault(key,n)
        for x,p in by.get(sv[n],[])[:6]:
            if equal(sp[n],lit[x]*p,budget): proved+=1; break
        else: open_+=x_in(by,sv[n])
    bad=[x for n,x in targets if equal(sp[n],lit[x],0) is not True]
    say('%d internal equalities proved, %d candidates left open (not needed), solver %s'%(proved,open_,solver)); req(not bad,'outputs not equal: '+' '.join(bad[:5]))
def x_in(by,k): return int(k in by)
# ------------------------------------------------------------------ hyp front end: N = a^2+b^2 mod 2^256
@lru_cache(None)
def relabel(t,pos,n): return sum(1<<m for m in range(1<<n) if t>>sum((m>>p&1)<<i for i,p in enumerate(pos))&1)
@lru_cache(None)
def essential(t,n):
    keep=tuple(i for i in range(n) if any((t>>m&1)!=(t>>(m^(1<<i))&1) for m in range(1<<n))); return keep,sum(1<<m for m in range(1<<len(keep)) if t>>sum((m>>j&1)<<i for j,i in enumerate(keep))&1)
@lru_cache(None)
def xortype(t,n):
    p=sum(1<<m for m in range(1<<n) if bin(m).count('1')&1); return 0 if t==p else 1 if t==p^((1<<(1<<n))-1) else None
@lru_cache(None)
def majtype(t,n): return [(p,o) for p in range(1<<n) for o in (0,1) if t==sum(1<<m for m in range(1<<n) if (bin(m^p).count('1')>=2)^o)]
def basis(n): return [sum(1<<m for m in range(1<<n) if m>>b&1) for b in range(n)]
@lru_cache(None)
def multilinear(t,n):
    c=[t>>m&1 for m in range(1<<n)]
    for b in range(n):
        for m in range(1<<n):
            if m>>b&1: c[m]-=c[m^(1<<b)]
    return tuple((tuple(q for q in range(n) if m>>q&1),z) for m,z in enumerate(c) if z)
def frontend(ins,G,lev,order,Nn,FN):
    """prove sum_{c>=2} 2^c N_c + (a0+b0) = a^2+b^2 (mod 2^256)"""
    MOD=1<<256; I=set(ins); num={x:k for k,x in enumerate(ins+order)}; cone=set(); st=[x for x,_ in Nn.values()]
    while st:
        x=st.pop()
        if x in cone or x in I: continue
        cone.add(x); st+=G[x][0]
    nodes=[x for x in order if x in cone]; cut={x:[((x,),2)] for x in ins}; tab={}          # tab: nets that depend on at most 7 inputs
    for x in nodes:
        f,t=G[x]; req(1<=len(f)<=2,'gate size'); res={}
        for la,ta in cut[f[0]]:
            for lb,tb in (cut[f[1]] if len(f)==2 else [((),0)]):
                L=tuple(sorted(set(la)|set(lb),key=num.get)); n=len(L)
                if n>3: continue
                F=(1<<(1<<n))-1; a=[relabel(ta,tuple(L.index(z) for z in la),n)]+([relabel(tb,tuple(L.index(z) for z in lb),n)] if len(f)==2 else [])
                k,r=essential(word(t,a,F),n); res.setdefault(tuple(L[z] for z in k),r)
        cut[x]=[((x,),2)]+sorted(res.items(),key=lambda z:(len(z[0]),-min([num[y] for y in z[0]],default=0)))[:24]
        s=[(y,) if y in I else tab[y][0] if y in tab else None for y in f]
        if None not in s and len(set().union(*s))<=7:
            l=tuple(sorted(set().union(*s))); n=len(l); tab[x]=(l,word(t,[relabel(2 if y in I else tab[y][1],tuple(l.index(z) for z in q),n) for y,q in zip(f,s)],(1<<(1<<n))-1))
    xs=defaultdict(list); ms=defaultdict(list); FA=defaultdict(list)
    for x in nodes:
        for l,t in cut[x][1:]:
            n=len(l)
            if n in (2,3):
                p=xortype(t,n)
                if p is not None: xs[l].append((x,p))
                for q in majtype(t,n): ms[l].append((x,)+q)
    for l in xs:
        for s,p in xs[l]:
            FA[s].append((l,p,None))
            for m,pm,om in ms.get(l,()): FA[s].append((l,p,(s,m,pm,om))); FA[m].append((l,p,(s,m,pm,om)))
    e=defaultdict(int); const=[0]; prod=defaultdict(int); dq=deque(); cnt=[0,0,0]
    def add(x,inv,w):
        if inv: const[0]+=w; w=-w
        e[x]=(e[x]+w)%MOD; dq.append(x)
    for c,(x,p) in Nn.items(): add(x,p,1<<c)
    fixed=lambda x: x in I or x in tab
    def drain():
        while dq:
            x=dq.popleft()
            if not e[x] or fixed(x): continue
            for l,p,f in FA[x]:
                if f is None:
                    if e[x]==MOD//2:                       # weight 2^255: s = p xor (sum of leaves) and the carry has weight 2^256
                        const[0]+=e[x]*p; e[x]=0; cnt[2]+=1
                        for y in l: add(y,0,MOD//2)
                        break
                    continue
                s,m,pm,om=f; ws,wm=e[s],e[m]
                if not ws or not wm: continue
                ps=(p+bin(pm).count('1'))&1; u=-ws if ps else ws; vv=-wm if om else wm
                if (vv-2*u)%MOD: continue
                const[0]+=ws*ps+wm*om; e[s]=e[m]=0; cnt[0]+=1    # literals: S'=s^ps, M'=m^om, leaves x'=x^pm,  S'+2M' = sum x'
                for b,y in enumerate(l): add(y,pm>>b&1,u)
                break
    def windows(roots):
        lv=set(roots); inner=[]
        for _ in range(60):
            op=[z for z in lv if z not in I]
            if not op: return
            h=max(op,key=lambda z:(lev[z],num[z])); lv.remove(h); inner.append(h); lv|=set(G[h][0])
            if any(z in lv for z in roots): continue
            l2=set(lv); in2=[]
            while any(z in tab for z in l2): h=max((z for z in l2 if z in tab),key=lambda z:(lev[z],num[z])); l2.remove(h); in2.append(h); l2|=set(G[h][0])
            if len(l2)>11: continue
            l=tuple(sorted(l2,key=num.get)); n=len(l); F=(1<<(1<<n))-1; val=dict(zip(l,basis(n)))
            for z in sorted(inner+in2,key=lev.get): val[z]=word(G[z][1],[val[y] for y in G[z][0]],F)
            yield l,val
    tried=set(); size=lambda w:min(w,MOD-w)
    def cell():
        st=sorted([(x,w) for x,w in e.items() if w and not fixed(x)],key=lambda z:-size(z[1]))[:80]
        for x,w in st:
            for y,z in [(None,0)]+st:
                if y is not None and (x==y or size(z)!=size(2*w%MOD) and not (size(z)==MOD//2 and size(w)==MOD//4)) or (x,y,w,z) in tried: continue
                tried.add((x,y,w,z)); ws=[(x,w)]+([(y,z)] if y else [])
                for l,val in windows([r for r,_ in ws]):
                    P=defaultdict(int)
                    for r,c in ws:
                        for k,d in multilinear(val[r],len(l)): P[tuple(l[q] for q in k)]+=c*d
                    P={k:c%MOD for k,c in P.items() if c%MOD}
                    if all(len(k)<2 or all(q in I for q in k) for k in P) and sum(len(k)==1 and k[0] not in I for k in P)<=5: return x,y,P
    drain()
    while True:
        r=cell()
        if r is None: break
        x,y,P=r; e[x]=0; cnt[1]+=1
        if y: e[y]=0
        for k,c in P.items():
            if not k: const[0]+=c
            elif len(k)==1: add(k[0],0,c)
            else: prod[tuple(sorted(k))]+=c
        drain()
    left=[x for x,w in e.items() if w and not fixed(x)]; req(not left,'%d adder nets unexplained'%len(left)); got=defaultdict(int); got.update(prod)
    for x,w in e.items():
        if not w: continue
        l,t=((x,),2) if x in I else tab[x]
        for k,d in multilinear(t,len(l)): got[tuple(sorted(l[q] for q in k))]+=d*w
    got[()]+=const[0]; got[('a[0]',)]+=1; got[('b[0]',)]+=1; want=defaultdict(int)
    for v in 'ab':
        for r in range(128):
            want[(f'{v}[{r}]',)]+=1<<2*r
            for s in range(r): want[tuple(sorted((f'{v}[{s}]',f'{v}[{r}]')))]+=1<<(r+s+1)
    req(all((got.get(k,0)-want.get(k,0))%MOD==0 for k in set(got)|set(want)),'front end is not a^2+b^2')
    say('front end proved: N = (a^2+b^2) mod 2^256 from %d adders, %d top cells and %d exact edge cells'%(cnt[0],cnt[2],cnt[1]))
# ------------------------------------------------------------------ drivers
def main(kind,fn,solver='glucose4'):
    selftest(); ins,outs,G,lev,order=read(fn); say('%s: %d gates, %d inputs, %d outputs'%(fn.split('/')[-1],len(order),len(ins),len(outs))); W=4096; F=(1<<W)-1; rnd=random.Random(2026)
    near=lambda Q: max(0,min((lambda m:m*m+rnd.choice([0,-1,1,2*m]))(rnd.getrandbits(Q)>>rnd.choice([0,0,0,1,rnd.randrange(Q)])),(1<<2*Q)-1))
    some=lambda n: rnd.getrandbits(n)>>rnd.choice([0,0,1,rnd.randrange(n)])
    if kind=='sqrt':
        Q=64; req(ins==[f'a[{i}]' for i in range(128)] and outs==[f'asqrt[{i}]' for i in range(64)],'port names')
        V=[some(128) if k%2 else near(64) for k in range(W)]; C=columns(V,128); iv=simulate(G,order,dict(zip(ins,C)),F); S=Spec(); N=[S.n('in',c) for c in range(128)]
        known={N[c]:(ins[c],1) for c in range(128)}; inp=dict(enumerate(C)); free=ins; body=order
    else:
        Q=128; req(ins==[f'{v}[{i}]' for v in 'ab' for i in range(128)] and outs==[f'hypotenuse[{i}]' for i in range(128)],'port names')
        A=[];B=[]
        for _ in range(1024):
            for L in (A,B): r=rnd.getrandbits(128); k=rnd.randrange(4); L.append(r if k==0 else r&rnd.getrandbits(128) if k==1 else r|rnd.getrandbits(128) if k==2 else r>>rnd.randrange(128))
        F1=(1<<1024)-1; v=simulate(G,order,dict(zip(ins,columns([a|b<<128 for a,b in zip(A,B)],256))),F1); first={}
        for x in sorted(order,key=lev.get): first.setdefault(v[x],(x,0)); first.setdefault(F1&~v[x],(x,1))
        C=columns([(a*a+b*b)%(1<<256) for a,b in zip(A,B)],256); req(all(C[c] in first for c in range(2,256)),'sum bits not found'); Nn={c:first[C[c]] for c in range(2,256)}
        frontend(ins,G,lev,order,Nn,None)
        # N_0 = a0 xor b0 and N_1 = a0 and b0, because N_0+2N_1 = a0+b0.  Bits 4.. become free variables; the logic of bits 2,3 stays in.
        cutn={x:(c,p) for c,(x,p) in Nn.items() if c>=4}; need=set(); st=list(outs)+[Nn[2][0],Nn[3][0]]; seen=set()
        while st:
            x=st.pop()
            if x in need or x in seen: continue
            if x in cutn or x in ins: seen.add(x); continue
            need.add(x); st+=G[x][0]
        lowin=sorted(x for x in seen if x in ins); req(set(lowin)<={f'{v}[{t}]' for v in 'ab' for t in range(3)},'root section uses unexpected inputs')
        low=defaultdict(list); [low[(a*a+b*b)&15].append((a,b)) for a in range(8) for b in range(8)]; V=[];AB=[]
        for k in range(W):
            n=some(256) if k%2 else near(128)
            if n&15 not in low: n=n&~15|rnd.choice(sorted(low))
            V.append(n); AB.append(rnd.choice(low[n&15]))
        C=columns(V,256); vals={x:(F&~C[c] if p else C[c]) for x,(c,p) in cutn.items()}
        for z in (0,1):
            for t,col in enumerate(columns([x[z] for x in AB],3)): vals[f'{"ab"[z]}[{t}]']=col
        free=list(vals); body=[x for x in order if x in need]; iv=simulate(G,body,vals,F); S=Spec(); a0=S.n('in','a0'); b0=S.n('in','b0')
        N=[S.n('xor3',a0,b0,S.n('zero')),S.n('and',a0,b0)]+[S.n('in',c) for c in range(2,256)]; known={a0:('a[0]',1),b0:('b[0]',1)}; known.update({N[c]:(x,-1 if p else 1) for c,(x,p) in Nn.items()})
        inp={'a0':vals['a[0]'],'b0':vals['b[0]']}; inp.update({c:C[c] for c in range(2,256)})
    q,zero=restoring(S,N,Q); sv=S.sim(inp,F); req(all(sv[z]==0 for z in zero) and [sv[x] for x in q]==columns([isqrt(x) for x in V],Q),'specification simulation')
    say('square-root section: %d gates against %d specification nodes'%(len(body),len(S.op))); sweep(S,G,body,free,known,zero,sv,iv,F,list(zip(q,outs)),solver)
    print('OFFICIAL VERIFIED: %s = %s for every input'%(kind,'floor(sqrt(a))' if kind=='sqrt' else 'floor(sqrt((a^2+b^2) mod 2^256))'))
if __name__=='__main__': main(*sys.argv[1:4])
