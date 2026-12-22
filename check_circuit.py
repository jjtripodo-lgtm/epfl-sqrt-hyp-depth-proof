#!/usr/bin/env python3
"""Independent certificate checker for the low-depth sqrt / hyp netlists.  Imports nothing from the generator.
usage: check_circuit.py sqrt|hyp netlist.blif certificate.json.gz
The certificate is plain JSON.  Everything is re-derived: LUT functions come from the BLIF, coefficient tables are read back out of the LUTs, error bounds are
recomputed with exact rationals."""
import sys,json,gzip,time
from fractions import Fraction as Fr
from collections import Counter,defaultdict
from functools import lru_cache
from math import isqrt,comb
sys.setrecursionlimit(100000)
kind,blif,cert=sys.argv[1:4]; T0=time.time()
def req(c,msg=''):
    if not c: raise SystemExit('PROOF CHECK FAILED: '+str(msg))
def conv(x):
    if isinstance(x,list): return tuple(conv(y) for y in x)
    if isinstance(x,dict): return {(int(k) if k.lstrip('-').isdigit() else k):conv(y) for k,y in x.items()}
    return x
def unique(p):
    d=dict(p)
    if len(d)!=len(p) or any(str(int(k))!=k for k in d if k.lstrip('-').isdigit()): raise SystemExit('PROOF CHECK FAILED: repeated or non-canonical JSON key')
    return d
D=conv(json.load(gzip.open(cert,'rt'),object_pairs_hook=unique)); fan,tt,nin,log=D['fan'],D['tt'],D['nin'],D['log']
TOP=2*len(fan)
def lit_ok(l): return type(l) is int and 0<=l<TOP
isint=lambda x: type(x) is int
isbit=lambda x: type(x) is bool or (type(x) is int and x in(0,1))
islits=lambda x: type(x) is tuple and all(map(lit_ok,x))
isnum=lambda x: type(x) is tuple and len(x)==3 and isint(x[0]) and type(x[1]) is bool and islits(x[2]) and len(x[2])>0
isnums=lambda x: type(x) is tuple and 1<=len(x)<=2 and all(map(isnum,x))
SHAPE={'heap':(isint,)*3,'const':(isint,)*2,'num':(isint,isnum,isint,isbit),'mul':(isint,isnum,isnum,isint,isbit),'sqr':(isint,isnum,isint,isbit),'d2':(isint,lit_ok,lit_ok),
 'row':(isint,lambda x:islits(x) and len(x)==3,lit_ok,lambda x:type(x) is tuple and all(y is None or lit_ok(y) for y in x)),'ppsq':(isint,isnum),'ppmul':(isint,isnums,isnums),
 'g3':(isint,isint,islits,lit_ok,lit_ok),'g1':(isint,isint,islits,lit_ok),'bitsum':(isint,islits),'table':(isint,islits,islits),
 'comp':(isint,lambda x:type(x) is tuple and all(type(z) is tuple and len(z)==3 and isint(z[0]) and islits(z[1]) and islits(z[2]) for z in x)),
 'final':(isint,lambda x:type(x) is dict and all(isint(k) and islits(v) and len(v)<=2 for k,v in x.items())),'adder':(isint,lambda x:type(x) is tuple and all(islits(c) and len(c)<=2 for c in x)),
 'gpraw':(isint,)*3+(lit_ok,)*2,'gpc':(isint,)*3+(lit_ok,)*2+(lambda x:type(x) is tuple and all(type(z) is tuple and len(z)==2 and all(map(isint,z)) for z in x),lambda x:islits(x) and len(x)==6),
 'craw':(isint,isint,lit_ok),'carry':(isint,isint,lit_ok,lambda x:islits(x) and len(x)==5),'sum':(isint,isint,lit_ok,lambda x:islits(x) and len(x)==5,lambda x:x is None or lit_ok(x)),
 'signterms':(isint,isint,lit_ok,lambda x:islits(x) and len(x)==5),'core':(lambda x:type(x) is dict,),'fin':(islits,islits,islits,lit_ok,islits)}
req(set(D)=={'nin','fan','tt','log','outs','k','norm'} and isint(nin) and len(fan)==len(tt),'certificate fields')
for e in log: req(type(e) is tuple and len(e)>0 and e[0] in SHAPE and len(e)==1+len(SHAPE[e[0]]) and all(f(x) for f,x in zip(SHAPE[e[0]],e[1:])),'record shape '+str(e[0] if e else e))
req(all(v is None for v in fan[:nin+1]) and all(type(f) is tuple and 2<=len(f)<=6 and len(set(f))==len(f) and all(isint(u) and 0<u<v for u in f) and isint(tt[v]) and 0<=tt[v]<1<<(1<<len(f)) for v,f in enumerate(fan) if v>nin),'gate list')
CORE=[e for e in log if e[0]=='core'][0][1] if any(e[0]=='core' for e in log) else {}
req(set(CORE)=={'Nb','Q','m','deg','q','q1','S','E','top','F'} and all(isint(CORE[x]) for x in('Q','m','deg','S','E')) and all(islits(CORE[x]) for x in('Nb','q','q1')) and len(CORE['Nb'])==2*CORE['Q'] and CORE['Q']==(64 if kind=='sqrt' else 128) and 2<CORE['m']<=20 and 0<CORE['deg']<=16,'core record')
def say(*a): print('[%5.1fs]'%(time.time()-T0),*a); sys.stdout.flush()
# ---------------------------------------------------------------- 1. the BLIF is the certified netlist
@lru_cache(None)
def cov2tt(cubes,k):
    on=0;pol=None
    for c in cubes:
        a,b=c.split() if k else ('',c); req(pol in (None,b) and b in('0','1') and len(a)==k and set(a)<=set('01-'),'bad cover'); pol=b
        idx=[0]
        for i,ch in enumerate(a):
            idx=idx if ch=='0' else [x|1<<i for x in idx] if ch=='1' else idx+[x|1<<i for x in idx]
        for x in idx: on|=1<<x
    full=(1<<(1<<k))-1
    return on if pol!='0' else full&~on
def read(fn):
    ins=[];outs=[];g=[];cur=None;buf='';models=0;ended=False
    raw=open(fn,'rb').read(); req(not raw.translate(None,b'\n'+bytes(range(32,127))),'only line feeds, spaces and printable ASCII are allowed')
    for l in raw.decode('ascii').split('\n'):
        l=l.split('#')[0].rstrip()
        if l.endswith('\\'): buf+=l[:-1]+' '; continue
        l=(buf+l).strip();buf=''
        if not l: continue
        req(not ended,'text after .end')
        if l[0]=='.':
            w=l.split(); req(models==1 or w[0]=='.model','missing .model')
            if w[0]=='.inputs': ins+=w[1:];cur=None
            elif w[0]=='.outputs': outs+=w[1:];cur=None
            elif w[0]=='.names': cur=[];g.append((w[1:-1],w[-1],cur))
            elif w[0]=='.model': models+=1; req(models==1,'more than one model'); cur=None
            else: req(w==['.end'],l); ended=True; cur=None
        else: req(cur is not None,'cover outside .names'); cur.append(l)
    req(ended and not buf,'missing .end'); return ins,outs,g
req(kind in('sqrt','hyp'),'kind')
req(sum(e[0]=='core' for e in log)==1 and sum(e[0]=='fin' for e in log)==1,'exactly one core and one fin record')
req(tuple([e for e in log if e[0]=='fin'][0][5])==tuple(D['outs']),'proved outputs are not the circuit outputs')
req(len({e[1] for e in log if e[0] in('heap','adder')})==sum(e[0] in('heap','adder') for e in log),'repeated object number')
ins,outs,G=read(blif)
WANT_IN,WANT_OUT=([f'a[{i}]' for i in range(128)],[f'asqrt[{i}]' for i in range(64)]) if kind=='sqrt' else ([f'{v}[{i}]' for v in 'ab' for i in range(128)],[f'hypotenuse[{i}]' for i in range(128)])
req(ins==WANT_IN and outs==WANT_OUT,'port names or order'); req(all(lit_ok(l) for l in tuple(D['outs'])+tuple(D['k'])+tuple(D['norm'])) and tuple(D['norm'])==tuple([e for e in log if e[0]=='core'][0][1]['Nb']),'literals')
req(len(ins)==nin and len(set(ins))==nin)
name2id={nm:i+1 for i,nm in enumerate(ins)}; outlit=D['outs']; po=dict(zip(outs,outlit)); req(len(outs)==len(outlit))
for f,o,c in G:
    if o[0]=='n' and o[1:].isascii() and o[1:].isdigit(): req(o not in name2id and str(int(o[1:]))==o[1:],'net name'); name2id[o]=int(o[1:])
    else: req(o in po,'net name')
flip={}
for o,l in po.items(): name2id.setdefault(o,l>>1); flip[o]=l&1
seen=set();defd=set()
for f,o,c in G:
    v=name2id[o]; req(o not in defd,'double def '+o); defd.add(o); k=len(f); req(k<=6)
    for x in f: req(x in name2id and not flip.get(x,0),'complemented output reused')
    fv=[name2id[x] for x in f]; t=cov2tt(tuple(c),k)
    req(k>=2,'buffers and constants are not used')
    if flip.get(o,0): t=~t&((1<<(1<<k))-1)
    req(v>nin and list(fan[v])==fv and tt[v]==t,'LUT mismatch '+o); seen.add(v)
for v in range(nin+1,len(fan)): req(all(0<u<v for u in fan[v]) and len(fan[v])<=6,'order')
for f,o,c in G:
    for x in f: req(x in defd or name2id[x]<=nin,'undefined '+x)
req(all(o in defd for o in outs))
say('BLIF matches certified netlist:',len(seen),'LUTs,',len(outs),'outputs (plus',len(fan)-1-nin-len(seen),'auxiliary definitions that no LUT reads)')
# ---------------------------------------------------------------- local function checks
@lru_cache(None)
def loc(key):
    """key=(out desc, input pattern, function name) -> bool"""
    desc,pat,fname=key; nv=max([p[0] for p in pat if p[0]>=0],default=-1)+1; f=F[fname]
    for m in range(1<<nv):
        x=[(p[1] if p[0]<0 else (m>>p[0]&1)^p[1]) for p in pat]
        if desc[0]=='c': y=desc[1]
        elif desc[0]=='v': y=(m>>desc[1]&1)^desc[2]
        else:
            _,t,pos,pol=desc; a=0
            for i,q in enumerate(pos): a|=(m>>q&1)<<i
            y=(t>>a&1)^pol
        if f(x)!=y: return False
    return True
F={}
def chk(out,inputs,fname,msg=''):
    req(lit_ok(out) and all(lit_ok(l) for l in inputs),'literal range'); ids={};pat=[]
    for l in inputs:
        v=l>>1
        if v==0: pat.append((-1,l&1)); continue
        if v not in ids: ids[v]=len(ids)
        pat.append((ids[v],l&1))
    v=out>>1
    if v==0: d=('c',out&1)
    elif v in ids: d=('v',ids[v],out&1)
    else:
        req(v>nin and all(u in ids for u in fan[v]),('support',fname,msg)); d=('t',tt[v],tuple(ids[u] for u in fan[v]),out&1)
    req(loc((d,tuple(pat),fname)),('function',fname,msg))
F['xor']=lambda x:sum(x)&1; F['c1']=lambda x:sum(x)>>1&1; F['c2']=lambda x:sum(x)>>2&1; F['and']=lambda x:int(all(x)); F['or']=lambda x:int(any(x))
F['pS']=lambda x:(x[0]*x[1]+x[2]*x[3]+x[4]*x[5])&1; F['pC']=lambda x:(x[0]*x[1]+x[2]*x[3]+x[4]*x[5])>>1
dig=lambda x:x[0]+x[1]-2*x[2]
def fb(x):
    d=dig(x); neg=int(d<0); a=x[3] if abs(d)==1 else x[4] if abs(d)==2 else 0; return a^neg
F['booth']=fb; F['neg']=lambda x:int(dig(x)<0); F['one']=lambda x:int(abs(dig(x))==1); F['two']=lambda x:int(abs(dig(x))==2)
F['G']=lambda x:x[0]|(x[1]&(x[2]|(x[3]&x[4]))); F['sumx']=lambda x:x[0]^F['G'](x[1:]); F['sumxx']=lambda x:x[0]^x[1]^F['G'](x[2:]); F['sum0']=lambda x:F['G'](x)
F['selx']=lambda y:(y[1] if y[2]^F['G'](y[3:]) else y[0])
def rawf(sh,what):
    nm=('raw',sh,what)
    if nm not in F:
        def f(x):
            s=0;p=1;j=0
            for i,k in enumerate(sh): v=sum(x[j:j+k]); s+=v<<i; p&=int(v>0); j+=k
            return s>>len(sh)&1 if what=='G' else p
        F[nm]=f
    return nm
# Booth row lemma for every width.  Let d=x0+x1-2x2 be the digit, A' the sign (or zero) extension of A, M=|d|A' formed bitwise as A'_j or A'_{j-1}.
#   d>=0: the row is M.  d<0: every bit is inverted, and the inverse of an L-bit two's complement word M is -M-1, so adding neg=1 gives -M=d*A.
#   One extra bit (signed A) or two (unsigned A) hold every value in [-2A,2A].  The loops below replay this for small widths:
#   sum_j booth(x,A_j,A_{j-1}) 2^j, read as two's complement over W=len(A)+1 (signed A, sign extended) or len+2 (unsigned) bits, plus neg = digit*A
for W in (1,2,3,4,5):
    for A in range(1<<W):
        for sg in (0,1):
            bits=[A>>i&1 for i in range(W)]; val=A-(sg*(bits[-1]<<W)); a=bits+([bits[-1]] if sg else [0,0])
            for t in range(8):
                x=[t&1,t>>1&1,t>>2&1]; pp=[fb(x+[a[j],a[j-1] if j else 0]) for j in range(len(a))]
                req(sum(p<<j for j,p in enumerate(pp))-(pp[-1]<<len(a))+F['neg'](x)==dig(x)*val,'booth lemma')
# Booth-folded square lemma for every width.  L_{i+1}-L_i=d_i 4^i, because -b_{2i-1}4^i in L_i becomes +b_{2i-1}4^i-2b_{2i+1}4^i+b_{2i}4^i more in
# L_{i+1}.  Hence L_{i+1}^2-L_i^2 = d_i 4^i (d_i 4^i + 2 L_i), and the sum telescopes from L_0=0 to L_last=A.  Replayed for small widths: A^2 = sum_i d_i 4^i (d_i 4^i + 2 L_i), L_i = two's complement value of the low 2i bits
for W in range(1,9):
    for A in range(1<<W):
        for sg in (0,1):
            b=[A>>i&1 for i in range(W)]; val=A-sg*(b[-1]<<W); bb=[0]+b+[b[-1] if sg else 0]*2; i=0; t=0
            while i<W+(0 if sg else 1):
                d=dig([bb[i],bb[i+1],bb[i+2]]); L=sum(bb[j+1]<<j for j in range(i))-(bb[i]<<i if i else 0); t+=(d<<i)*((d<<i)+2*L); i+=2
            req(t==val*val,'square lemma')
# ---------------------------------------------------------------- 2. word level objects
class Hp: closed=False
def live(h): req(not h.closed,'change to a finished heap'); return h
heaps={};adders={}
def keyhi(k): return k[0]+len(k[2])
sums={}      # adder id -> {i: lit}
def expand_bit(h,w,l,neg):
    req(lit_ok(l) and type(w) is int,'literal range'); live(h)
    if w>=h.top or l==0: return
    if w<h.lo:
        if neg: h.dlo-=Fr(2)**w
        else: h.dhi+=Fr(2)**w
        return
    if neg: h.K-=1<<(w-h.lo); l^=1
    if l==1: h.K+=1<<(w-h.lo)
    elif l: h.c[w][l]+=1
it=iter(log)
def row_loss(sign,lo):
    """Range of (row value - kept part) for a Booth row whose columns below lo are dropped together with its +1 correction.
    The row is a two's complement number: columns below the sign column have positive weight, the sign column has weight -2^sign.
    With lowest column r: positive dropped weight is at most 2^min(lo,sign)-2^r and the correction adds at most 2^r.
    If the sign column is dropped too, up to 2^sign is subtracted."""
    w=Fr(2)**min(lo,sign); return (-w if sign<lo else Fr(0)),w
def booth_digits(h,A,B,shift,neg,row):
    """consume Booth rows of A*(+-B)*2^shift"""
    lo,sg,b=B; bb=[0]+list(b)+[b[-1] if sg else 0]*2; i=0
    # digits: sum over i even of (b_{i-1}+b_i-2b_{i+1}) 4^{i/2} equals B when sign (or zero) extended far enough
    while i<len(b)+(0 if sg else 1):
        x=(bb[i],bb[i+1],bb[i+2]); 
        if neg: x=tuple(l^1 for l in x)
        row(h,A,x,lo+i+shift); i+=2
def eat_row(h,A,x,w):
    alo,sg,ab=A; a=list(ab)+([ab[-1]] if sg else [0,0]); lo=alo+w
    e=next(it); req(e[0]=='row' and e[1]==h.id and e[2]==x,'row order'); ng,pp=e[3],e[4]
    if not (x[0]==x[1]==x[2] and x[0]<2): chk(ng,x,'neg')
    else: ng=0
    if ng==0 and all(v==0 for v in x): return
    if all(v==1 for v in x): return
    dropped=False; n=len(a)
    for j in range(n):
        c=lo+j
        if c>=h.top: break
        if c<h.lo: dropped=True; continue
        chk(pp[j],[*x,a[j],a[j-1] if j else 0],'booth'); expand_bit(h,c,pp[j],j==n-1)
    if dropped: a_,b_=row_loss(lo+n-1,h.lo); h.dlo+=a_; h.dhi+=b_
    else: expand_bit(h,lo,ng,False)
def flush_pairs(h):
    if h.pairs is None: return
    req(not +h.pairs,'unconsumed products'); h.pairs=None
def add_pair(h,w,a,b):
    if a==0 or b==0: return
    if w<h.lo: h.dhi+=Fr(2)**w; return
    if w>=h.top: return
    if a==1: expand_bit(h,w,b,False)
    elif b==1 or a==b: expand_bit(h,w,a,False)
    else: h.pairs[(w,min(a,b),max(a,b))]+=1
tables={}
def tabulate(m,bits,outl):
    N=1<<m; val={};full=(1<<N)-1
    for i,l in enumerate(bits):
        p=((1<<(1<<i))-1)<<(1<<i)
        w=1<<(i+1)
        while w<N: p|=p<<w; w*=2
        req(l>1 and (l>>1) not in val); val[l>>1]=p^(full if l&1 else 0)
    def ev(v):
        st=[v]
        while st:
            u=st[-1]
            if u in val: st.pop(); continue
            req(u>nin,'table support'); need=[x for x in fan[u] if x not in val]
            if need: st+=need; continue
            c=[full if tt[u]>>i&1 else 0 for i in range(1<<len(fan[u]))]
            for x in fan[u]: x=val[x]; c=[(c[2*i]&~x)|(c[2*i+1]&x) for i in range(len(c)//2)]
            val[u]=c[0]; st.pop()
        return val[v]
    r=[]
    for l in outl: r.append((full if l&1 else 0) if l<2 else ev(l>>1)^(full if l&1 else 0))
    strs=[format(x,'0%db'%N)[::-1] for x in r]
    return [int(''.join(s)[::-1],2) for s in zip(*strs)]
def seg_paths(A,i,t):
    """is (G1,P1,G2,P2,c) a valid decomposition of the carry into column i?"""
    G1,P1,G2,P2,c=t
    def ends(hi,g,p): return ([hi+1] if (g,p)==(0,1) else [])+[lo for lo in A.gp[hi].get((g,p),())]
    for a in ends(i-1,G1,P1):
        for b in ends(a-1,G2,P2):
            if b==0 and c==0: return True
            if c in A.carry.get(b,()): return True
    return False
defs={}   # Num key -> ('sum',heap id) for nonredundant results ; ('row',heap id,index) for carry-save rows
order=[]
for e in it:
    t=e[0]
    if t=='table': tables[tuple(e[3])]=(e[1],tuple(e[2]),tabulate(e[1],e[2],e[3]))
    elif t=='heap':
        h=Hp(); h.id,h.lo,h.top=e[1:4]; req(type(h.lo) is int and type(h.top) is int and h.lo<h.top,'heap range'); h.K=0; h.dlo=h.dhi=Fr(0); h.c=defaultdict(Counter); h.terms=[]; h.pairs=None; h.Kc=0; heaps[h.id]=h
    elif t=='const': h=live(heaps[e[1]]); req(type(e[2]) is int,'constant'); h.K+=e[2]; h.Kc+=e[2]
    elif t=='num':
        h=live(heaps[e[1]]); lo,sg,b=e[2]; h.terms.append(e[2:]); h.terms[-1]=('num',)+h.terms[-1]
        for i,l in enumerate(b): expand_bit(h,lo+i+e[3],l,e[4]^(sg and i==len(b)-1))
    elif t=='mul':
        h=live(heaps[e[1]]); h.terms.append(('mul',)+e[2:]); booth_digits(h,e[2],e[3],e[4],e[5],eat_row)
    elif t=='sqr':
        h=live(heaps[e[1]]); h.terms.append(('sqr',)+e[2:]); lo,sg,b=e[2]; shift,neg=e[3:]; bb=[0]+list(b)+[b[-1] if sg else 0]*2; i=0; m=len(b)
        # A^2 = sum_i d_i 4^i ( d_i 4^i + 2 L_i ),  L_i = two's complement value of the low 2i bits
        while i<m+(0 if sg else 1):
            x=(bb[i],bb[i+1],bb[i+2]); y=tuple(l^1 for l in x) if neg else x
            if i: eat_row(h,(lo,True,tuple(bb[j+1] for j in range(i))),y,lo+i+1+shift)
            q=next(it); req(q[0]=='d2' and q[1]==h.id); chk(q[2],x,'one'); chk(q[3],x,'two'); w=lo+i
            expand_bit(h,2*w+shift,q[2],neg); expand_bit(h,2*w+2+shift,q[3],neg); i+=2
    elif t=='ppsq':
        h=live(heaps[e[1]]); req(h.pairs is None,'second product set'); h.pairs=Counter(); lo,sg,b=e[2]; req(not sg); h.terms.append(('ppsq',e[2]))
        for i in range(len(b)):
            add_pair(h,2*(lo+i),b[i],b[i])
            for j in range(i): add_pair(h,2*lo+i+j+1,b[i],b[j])
    elif t=='ppmul':
        h=live(heaps[e[1]]); req(h.pairs is None,'second product set'); h.pairs=Counter(); h.terms.append(('ppmul',e[2],e[3]))
        for A in e[2]:
            for B in e[3]:
                req(not A[1] and not B[1])
                for i,u in enumerate(A[2]):
                    for j,v in enumerate(B[2]): add_pair(h,A[0]+i+B[0]+j,u,v)
    elif t in('g3','g1'):
        h=live(heaps[e[1]]); w=e[2]; x=e[3]; req(h.pairs is not None and len(x)==(6 if t=='g3' else 2),'product group size')
        for i in range(0,len(x),2):
            k=(w,min(x[i],x[i+1]),max(x[i],x[i+1])); req(h.pairs[k]>0,'pair not owed'); h.pairs[k]-=1
        if t=='g3': chk(e[4],x,'pS'); chk(e[5],x,'pC'); expand_bit(h,w,e[4],False); expand_bit(h,w+1,e[5],False)
        else: chk(e[4],x,'and'); expand_bit(h,w,e[4],False)
    elif t=='comp':
        h=live(heaps[e[1]]); flush_pairs(h); W=h.top-h.lo; K=h.K%(1<<W); c=h.c; h.closed=True; order.append(h)
        for i in range(W):
            if K>>i&1: c[h.lo+i][1]+=1
        fin=next(it); req(fin[0]=='final' and fin[1]==h.id)
        for col,x,o in e[2]:
            for l in x:
                if l: req(c[col][l]>0,'compressor input'); c[col][l]-=1
            req(2<=len(x)<=6 and len(o)==(3 if len(x)>3 else 2) and h.lo<=col<h.top,'compressor shape')
            for f,(w,l) in zip(('xor','c1','c2'),enumerate(o)):
                chk(l,x,f)
                if l and col+w<h.top: c[col+w][l]+=1
        for i in range(h.lo,h.top):
            req(+c[i]==Counter(l for l in fin[2].get(i,()) if l),'final columns'); req(len(fin[2].get(i,()))<=2)
        h.fin=[tuple(fin[2].get(i,())) for i in range(h.lo,h.top)]
        for r in (0,1): defs[(h.lo,False,tuple((f+(0,0))[r] for f in h.fin))]=('row',h.id,r)
        h.c=None
    elif t=='adder':
        A=Hp(); A.id=e[1]; A.cols=e[2]; A.gp=defaultdict(dict); A.carry=defaultdict(set); A.carry[0].add(0); A.sum={}; adders[A.id]=A; req(all(len(c)<=2 for c in A.cols))
        A.src=[h for h in order[-1:] if getattr(h,'closed',False) and [tuple(x) for x in h.fin]==list(A.cols)]
        if A.src: A.src[0].adder=A
    elif t=='gpraw':
        A=adders[e[1]]; hi,lo=e[2:4]; req(0<=lo<=hi<len(A.cols),'segment range'); sh=tuple(len(A.cols[i]) for i in range(lo,hi+1)); x=[l for i in range(lo,hi+1) for l in A.cols[i]]
        chk(e[4],x,rawf(sh,'G')); chk(e[5],x,rawf(sh,'P')); A.gp[hi].setdefault((e[4],e[5]),set()).add(lo)
    elif t=='gpc':
        A=adders[e[1]]; hi,lo,G_,P_,bnd,(G2,P2,G1,P1,G0,P0)=e[2:]; parts=[(G2,P2),(G1,P1),(G0,P0)]; x=hi
        for (a,b),gp in zip(bnd,parts): req(a==x and b in A.gp[a].get(gp,()),'segment'); x=b-1
        req(len(bnd)<=3 and x==lo-1 and all(p==(0,1) for p in parts[len(bnd):]),'segment cover'); chk(G_,[G2,P2,G1,P1,G0],'G'); chk(P_,[P2,P1,P0],'and'); A.gp[hi].setdefault((G_,P_),set()).add(lo)
    elif t=='craw':
        A=adders[e[1]]; i=e[2]; req(0<=i<=len(A.cols),'carry column'); x=[l for j in range(i) for l in A.cols[j]]; chk(e[3],x,rawf(tuple(len(A.cols[j]) for j in range(i)),'G')); A.carry[i].add(e[3])
    elif t=='carry': A=adders[e[1]]; req(len(e[4])==5,'carry terms'); req(seg_paths(A,e[2],e[4]),'carry terms'); chk(e[3],e[4],'G'); A.carry[e[2]].add(e[3])
    elif t=='sum':
        A=adders[e[1]]; i,r,tm,x=e[2:]; req(0<=i<len(A.cols),'sum column'); req(len(tm)==5,'carry terms'); req(seg_paths(A,i,tm),'sum terms'); c=A.cols[i]
        if x is None: req(len(c)==2 and tm[2:4]==(0,1)); chk(r,[*c,*tm],'sumxx')
        else: chk(x,c,'xor') if c else req(x==0); chk(r,[x,*tm],'sumx')
        A.sum[i]=r
    elif t=='signterms': A=adders[e[1]]; req(0<=e[2]<len(A.cols) and len(e[4])==5,'sign column'); req(seg_paths(A,e[2],e[4])); c=A.cols[e[2]]; chk(e[3],c,'xor') if c else req(e[3]==0); A.sign=(e[2],e[3],tuple(e[4]))
    elif t=='bitsum':
        h=live(heaps[e[1]]); h.terms.append(('bitsum',tuple(e[2])))
        for i,l in enumerate(e[2]): expand_bit(h,i,l,False)
    elif t=='core': core=e[1]
    elif t=='fin': fin_=e[1:]
    else: req(False,t)
say('every LUT group checked:',len(heaps),'bit heaps,',len(adders),'adders,',len(tables),'tables')
# ---------------------------------------------------------------- 3. arithmetic meaning
Nb,Q,m,deg,qh,q1=[core[x] for x in('Nb','Q','m','deg','q','q1')]; B2=2*Q; p=m-2; two=Fr(2)
qh=list(qh)[:Q]; q1=list(q1)[:Q]
lkey=(-(B2-2),False,tuple(Nb[:B2-m])); idx=tuple(Nb[B2-m:])
def sumnum(h,signed=False,frm=0,cnt=None):
    A=h.adder; W=h.top-h.lo; cnt=W if cnt is None else cnt; return tuple(A.sum[i] for i in range(frm,frm+cnt))
coef={}      # key -> (power index filled later, list of rational scale ints, lo)
@lru_cache(None)
def getcoef(k):
    lo,sg,b=k; key=tuple(b)
    for o,(mm,ix,v) in tables.items():
        if len(o)==len(b) and all(x==y or (i==len(b)-1 and sg) for i,(x,y) in enumerate(zip(o,b))):
            req(mm==m and ix==idx,'table index')
            if sg:
                r=[];top=b[-1]; req(top<2 or top==o[-1],'coefficient sign')
                for h_ in range(1<<m):
                    w=v[h_]; sb=(w>>(len(b)-1))&1 if top>1 else top; w=(w&((1<<(len(b)-1))-1))-(sb<<(len(b)-1)); r.append(w)
            else: r=v
            return lo,r
    return None
class Pow:   # value = l^k - e , e in [lo,hi], 0<=value<=mx
    def __init__(s,k,lo,hi,mx): s.k,s.lo,s.hi,s.mx=k,lo,hi,mx
lp=lambda k: two**(-p*k)
powrows={}   # frozenset? key tuple of row keys -> Pow
powrows[(lkey,)]=Pow(1,Fr(0),Fr(0),lp(1))
byTop=defaultdict(list)
def register(rows,P): powrows[rows]=P; byTop[(len(rows),tuple(keyhi(r) for r in rows))].append(rows)
byTop[(1,(keyhi(lkey),))].append((lkey,))
def getpow(rows):
    rows=tuple(rows)
    for rr in (rows,rows[::-1]):
        if rr in powrows: return powrows[rr]
    for rr in (rows,rows[::-1]):
        for base in byTop.get((len(rr),tuple(keyhi(r) for r in rr)),()):
            ok=all(not a[1] and not b[1] and a[0]>=b[0] and tuple(b[2][a[0]-b[0]:])==tuple(a[2]) for a,b in zip(rr,base))
            if ok:
                P=powrows[base]; r=Pow(P.k,P.lo,P.hi+sum((two**a[0] for a,b in zip(rr,base) if a[0]>b[0]),Fr(0)),P.mx); powrows[rr]=r; return r
    return None
def prodbound(A,B,h):
    """value = A.value*B.value - d + K ; returns Pow"""
    a,b=lp(A.k),lp(B.k); K=Fr(h.Kc)*two**h.lo
    c=[(x*u) for x in (A.lo,A.hi) for u in (Fr(0),b)]; d=[(x*u) for x in (B.lo,B.hi) for u in (Fr(0),a)]; q=[x*y for x in (A.lo,A.hi) for y in (B.lo,B.hi)]
    lo=min(c)+min(d)-max(q)+h.dlo-K; hi=max(c)+max(d)-min(q)+h.dhi-K; mx=A.mx*B.mx+K-h.dlo
    # value = A*B - loss + K with A,B >= 0 and loss <= dhi, so K >= dhi keeps it non-negative; grouped products must lose nothing downwards
    req((h.dlo==0 and h.Kc==0) if h.pairsok else K-h.dhi>=0,'non-negativity'); req(mx<two**h.top,'overflow'); return Pow(A.k+B.k,lo,hi,mx)
polys={}     # Num bits (sum) -> dict(poly={k:coef index}, lo, hi)
cmax={}; Cval={}
def coefterm(k_key,power):
    c=getcoef(k_key)
    if c is None: return None
    lo,v=c; Cval.setdefault(power,(lo,v)); req(Cval[power]==(lo,v),'coefficient reuse')
    vv=v[1<<(m-2):]; mn,mx=min(vv)*two**lo,max(vv)*two**lo; cmax[power]=(mn,mx); return mn,mx
Sheap=heaps[core['S']]; Eheap=heaps[core['E']]
def itv(a,b,c,d): z=[a*c,a*d,b*c,b*d]; return min(z),max(z)
def is_q(k): return k[0]==0 and not k[1] and list(k[2][:Q])==list(qh)
for h in order:
    if not getattr(h,'closed',False): continue
    ts=h.terms; kinds={t[0] for t in ts}
    if h is Eheap: continue
    h.pairsok=kinds<={'ppsq','ppmul'}
    if kinds<={'ppsq','ppmul'} and len(ts)==1 or (kinds=={'sqr'} and len(ts)==1):
        if ts[0][0]=='ppmul': P=prodbound(getpow(ts[0][1]),getpow(ts[0][2]),h)
        else: A=getpow((ts[0][1],)); req(ts[0][0]=='ppsq' or ts[0][2:]==(0,False)); P=prodbound(A,A,h)
    elif kinds=={'mul'} and not any(getcoef(t[2]) for t in ts):
        req(len({t[2] for t in ts})==1 and all(t[3:]==(0,False) for t in ts)); P=prodbound(getpow([t[1] for t in ts]),getpow((ts[0][2],)),h)
    elif kinds=={'sqr'}: continue      # a^2+b^2 of hyp, handled below
    else:                              # linear form  sum_k c_k l^(k-base)  (+ l^s B_j products)
        groups=defaultdict(list); poly={}; lo=-h.dhi; hi=-h.dlo; const=None    # value - poly(l) in [lo,hi]
        for t in ts:
            if t[0]=='num': req(const is None and t[2:]==(0,False)); const=t[1]
            else: req(t[0]=='mul' and t[3:]==(0,False)); groups[t[2]].append(t[1])
        mags=Fr(0)
        for B,rows in groups.items():
            P=getpow(rows); req(P is not None,('unknown power',len(rows),[(r[0],keyhi(r),r[1],len(r[2])) for r in rows],[(k,[(r[0],keyhi(r)) for x in v2 for r in x]) for k,v2 in byTop.items()]))
            if getcoef(B): poly[('c',B)]=P.k; c0,c1=None,None; lo_,v=getcoef(B); vv=v[1<<(m-2):]; c0,c1=min(vv)*two**lo_,max(vv)*two**lo_; el=eh=Fr(0)
            else:
                base=None
                for (bits,plo),info in polys.items():
                    if plo<=B[0] and B[1] and tuple(bits[B[0]-plo:])==tuple(B[2]): base=info; cutw=B[0]-plo
                req(base is not None,'unknown block'); poly[('B',id(base))]=(P.k,base); c0,c1=base['rng']; el=base['lo']-(two**B[0] if cutw else 0); eh=base['hi']
                c0+=el; c1+=eh
            # rows*B = (l^k - e)(Bpoly + eB)
            x=itv(-P.hi,-P.lo,c0,c1); y=itv(Fr(0),lp(P.k),el,eh); lo+=x[0]+y[0]; hi+=x[1]+y[1]; mags+=lp(P.k)*max(abs(c0),abs(c1))+max(abs(x[0]),abs(x[1]))
        lo_,v=getcoef(const); vv=v[1<<(m-2):]; c0,c1=min(vv)*two**lo_,max(vv)*two**lo_; poly[('c',const)]=0
        K=Fr(h.Kc)*two**h.lo; lo+=K; hi+=K
        info=dict(poly=poly,lo=lo,hi=hi,rng=(c0-mags,c1+mags),h=h)
        if h is not Sheap:
            req(-two**(h.top-1)<=info['rng'][0]+min(lo,0) and info['rng'][1]+max(hi,0)<two**(h.top-1),'block range'); polys[(sumnum(h),h.lo)]=info
        else: Sinfo=info
        continue
    # register results
    if hasattr(h,'adder'): register(((h.lo,False,sumnum(h)),),P)
    # the two rows equal the value itself only if nothing wrapped: true for sums of non-negative terms below 2^top, not for Booth heaps
    if h.pairsok: rows=tuple((h.lo,False,tuple((f+(0,0))[r] for f in h.fin)) for r in(0,1)); register(rows,P)
# flatten S into sum_k c_k l^k
flat={}
def flatten(info,base):
    for t,v in info['poly'].items():
        if t[0]=='c': req(base+v not in flat); flat[base+v]=getcoef(t[1])
        else: flatten(v[1],base+v[0])
flatten(Sinfo,0); req(sorted(flat)==list(range(deg+1)),'polynomial terms')
say('summation error (R - polynomial) in units of the last place 2^-%d: [%.6f, %.6f]'%(Q-1,float(Sinfo['lo']*two**(Q-1)),float(Sinfo['hi']*two**(Q-1))))
# ---------------------------------------------------------------- 4. polynomial versus square root, every table entry, exact integers
GB=2*Q+80; DD=deg+4; hh=1<<GB
binom=[Fr(1)]
for k in range(1,DD+2): binom.append(binom[-1]*(Fr(1,2)-k+1)/k)
SUB=16; emin=0;emax=0
# work in t in [0,1], l=t*2^-p ; coefficients scaled by 2^GB. Bernstein bounds on SUB pieces.
Bern=[[Fr(comb(j,i),comb(DD,i)) for i in range(j+1)] for j in range(DD+1)]; Lc=1
from math import lcm
for r in Bern:
    for x in r: Lc=lcm(Lc,x.denominator)
BI=[[int(x*Lc) for x in r] for r in Bern]
sh_=[[ [comb(k,i)*(s**(k-i)) for i in range(k+1)] for k in range(DD+1)] for s in range(SUB)]
for hx in range(1<<(m-2),1<<m):
    # x0 = hx*2^-(m-2)
    s=isqrt((hx<<(2*GB))>>(m-2)); pw=s; d=[]
    tcoef=[]
    for k in range(DD+1):
        tc=(pw*binom[k].numerator//binom[k].denominator)>>(p*k); d.append(-tc)
        pw=(pw<<(m-2))//hx
    for k,(lo,v) in flat.items(): d[k]+=(v[hx]<<(GB+lo-p*k)) if GB+lo-p*k>=0 else req(False,'scale')
    # Taylor remainder of sqrt, Lagrange form: |binom_{D+1}| x0^{1/2-D-1} l^{D+1}
    rem=(abs(int(pw*abs(binom[DD+1]))+1)>>(p*(DD+1)))+1; slack=rem+(DD+1)*8
    # t=(s+u)/SUB: scale by SUB^DD
    dd=[d[k]*SUB**(DD-k) for k in range(DD+1)]
    for sN in range(SUB):
        e=[0]*(DD+1)
        for k in range(DD+1):
            dk=dd[k]
            for i,c in enumerate(sh_[sN][k]): e[i]+=dk*c
        for j in range(DD+1):
            b=sum(BI[j][i]*e[i] for i in range(j+1))
            if b>emax: emax=b
            if b<emin: emin=b
    sl=slack
    smax=max(sl,globals().get('smax',0))
scale=Fr(1,Lc*SUB**DD*hh); amin=emin*scale-Fr(smax,hh); amax=emax*scale+Fr(smax,hh)
say('polynomial - sqrt over all %d table entries: [-2^%.2f, 2^%.2f]'%(3<<(m-2),__import__('math').log2(-amin),__import__('math').log2(amax)))
Rlo=Sinfo['lo']+amin; Rhi=Sinfo['hi']+amax; ulp=two**-(Q-1)
req(Rlo>=0 and Rhi<ulp,('R must satisfy sqrt<=R<sqrt+ulp',float(Rlo/ulp),float(Rhi/ulp)))
req(Sheap.top>=2)   # R<2+ulp<4
say('PROVED sqrt(X) <= R < sqrt(X)+ulp : margins [%.4f, %.4f] ulp'%(float(Rlo/ulp),float(Rhi/ulp)))
fr=-(Q-1)-Sheap.lo; sb=[Sheap.adder.sum[fr+i] for i in range(Q+1)]; req(sb[:Q]==list(qh),'q bits'); qfull=(0,False,tuple(sb))
# ---------------------------------------------------------------- 5. exact correction
h=Eheap; req(h is not Sheap and h.closed and h.Kc==0 and h.lo==0 and h.top==Q+2 and h.dlo==h.dhi==0 and h.terms==[('sqr',qfull,0,False),('bitsum',tuple(l^1 for l in Nb[:Q+2]))],'E square')
# E = q^2 + (2^top-1-N) = q^2-N-1 (mod 2^top); q^ in {q,q+1} gives |E| <= 2q+1 < 2^(top-1), so the top bit is 1 iff q^^2<=N iff q^=q
A=h.adder; req(A.sign[0]==Q+1,'sign column'); qa,qm,sg,nz,outl=fin_; tm=A.sign[2]; req(tuple(sg)==(A.sign[1],tm[0],tm[1],tm[4]) and tm[2:4]==(0,1),'sign terms')
F['sel4']=lambda y:(y[1] if y[2]^(y[3]|(y[4]&y[5])) else y[0])
dec=[B for B in adders.values() if list(B.cols)==[(b,1) for b in qh]]; req(dec and [dec[0].sum[i] for i in range(Q)]==list(q1),'q-1')
# ---------------------------------------------------------------- 6. symbolic evaluation of the multiplexer networks
@lru_cache(None)
def red(t,pat):
    """pat: per input 0/1 constant or 2 = free. -> ('c',b) | ('i',j,pol) | ('x',)"""
    fr=[i for i,q in enumerate(pat) if q==2]; vals=[]
    for mm in range(1<<len(fr)):
        a=sum((q&1)<<i for i,q in enumerate(pat) if q<2)
        for b,i in enumerate(fr): a|=(mm>>b&1)<<i
        vals.append(t>>a&1)
    if len(set(vals))==1: return ('c',vals[0])
    for b,i in enumerate(fr):
        for pol in (0,1):
            if all(x==(mm>>b&1)^pol for mm,x in enumerate(vals)): return ('i',i,pol)
    return ('x',)
def symb(targets,val):
    """val: var -> ('c',b)|('l',var,pol); returns values of the target literals; unknown nets become ('x',var)"""
    def ev(v):
        st=[v]
        while st:
            u=st[-1]
            if u in val: st.pop(); continue
            req(u>nin,'free input reached in symbolic evaluation'); need=[y for y in fan[u] if y not in val]
            if need: st+=need; continue
            xs=[val[y] for y in fan[u]]; r=red(tt[u],tuple(x[1] if x[0]=='c' else 2 for x in xs))
            if r[0]=='c': val[u]=r
            elif r[0]=='i': x=xs[r[1]]; val[u]=(x[0],x[1],x[2]^r[2])
            else: val[u]=('l',-u,0)     # opaque new symbol
            st.pop()
        return val[v]
    out=[]
    for l in targets:
        if l<2: out.append(('c',l)); continue
        x=ev(l>>1); out.append(('c',x[1]^(l&1)) if x[0]=='c' else (x[0],x[1],x[2]^(l&1)))
    return out
lit=lambda l:('c',l) if l<2 else ('l',l>>1,l&1)
# output selection
gate=lambda l,q:(l,q)
a0=[None,None]
for i in range(Q):
    if i: chk(outl[i],[qm[i],qa[i],*sg],'sel4')
f0=fan[outl[0]>>1]
# output bit 0 uses qa[0]&nz and qm[0]&nz: find the two gates among the fanins
ga=[u for u in f0 if u>nin and set(fan[u])=={qa[0]>>1,nz>>1}]; gm=[u for u in f0 if u>nin and set(fan[u])=={qm[0]>>1,nz>>1}]; req(len(ga)==1 and len(gm)==1)
pa=[2*ga[0]+s for s in(0,1) if loc((('t',tt[ga[0]],tuple({qa[0]>>1:0,nz>>1:1}[u] for u in fan[ga[0]]),s),((0,qa[0]&1),(1,nz&1)),'and'))]
pm=[2*gm[0]+s for s in(0,1) if loc((('t',tt[gm[0]],tuple({qm[0]>>1:0,nz>>1:1}[u] for u in fan[gm[0]]),s),((0,qm[0]&1),(1,nz&1)),'and'))]
req(len(pa)==1 and len(pm)==1); chk(outl[0],[pm[0],pa[0],*sg],'sel4')
# nz = OR of every primary input
leaves=set();st=[nz]
while st:
    l=st.pop(); v=l>>1; req(l&1==0)
    if v<=nin: leaves.add(v); continue
    k=len(fan[v]); req(tt[v]==(1<<(1<<k))-2,'OR tree'); st+=[2*u for u in fan[v]]
req(leaves==set(range(1,nin+1)),'nz support')
# raw N bits
if kind=='sqrt': raw=[2*(i+1) for i in range(B2)]; req(nin==128 and Q==64)
else:
    req(nin==256 and Q==128); cand=[h for h in order if h.terms==[('sqr',(0,False,tuple(2*(i+1) for i in range(128))),0,False),('sqr',(0,False,tuple(2*(i+129) for i in range(128))),0,False)]]
    req(len(cand)==1 and cand[0].lo==0 and cand[0].top==256 and cand[0].dlo==cand[0].dhi==0 and cand[0].Kc==0,'a^2+b^2'); raw=[cand[0].adder.sum[i] for i in range(256)]
    say('N = (a^2+b^2) mod 2^256 proved')
req(len({l>>1 for l in raw})==B2 and all(l>1 for l in raw))
kl=D['k']; nk=len(kl); names=ins[:]
def withraw(j,pat):
    """leading pair j has bits pat, everything above is 0, everything below is free"""
    val={}
    for i,l in enumerate(raw):
        pr=(B2-1-i)//2
        if pr<j: val[l>>1]=('c',l&1)
        elif pr==j: val[l>>1]=('c',(pat>>(i&1)&1)^(l&1))
        else: val[l>>1]=('l',l>>1,0)
    return val
for j in range(Q):
    for pat in (1,2,3):
        val=withraw(j,pat); r=symb(list(Nb)+list(kl),val)
        req(all(x[0]=='c' for x in r[B2:]) and sum(x[1]<<i for i,x in enumerate(r[B2:]))==j,('shift amount',j,pat))
        for i in range(B2):
            s=i-2*j; e=('c',0) if s<0 else None
            if e is None: l=raw[s]; x=val[l>>1]; e=('c',x[1]^(l&1)) if x[0]=='c' else ('l',x[1],l&1)
            req(r[i]==e,('normaliser',j,pat,i))
val={l>>1:('c',l&1) for l in raw}; r=symb(list(kl),val); req(all(x[0]=='c' for x in r)); k0=sum(x[1]<<i for i,x in enumerate(r)); req(k0==Q-1,'zero case')
say('normaliser proved for all',Q,'leading positions x 3 patterns, and N=0 gives shift',k0)
kvar={l>>1 for l in kl}; req(len(kvar)==nk)
for j in range(Q):
    for src,dst in ((qh,qa),(q1,qm)):
        val={l>>1:('l',l>>1,0) for l in src if l>1}; req(not(set(val)&kvar)); val.update({l>>1:('c',(j>>i&1)^(l&1)) for i,l in enumerate(kl)})
        r=symb(dst,val); req(r==[lit(src[i+j]) if i+j<Q else ('c',0) for i in range(Q)],('final shift',j))
say('final right shift proved for every amount')
print("""
VERIFIED: for every input, outputs = floor(sqrt(N)) with N = %s.
  N=0: %soutput bit 0 is gated by nz, bits above 0 are shifted out (shift %d).
  N>0: X=N*4^k*2^-%d lies in [1,4); sqrt(X)<=R<sqrt(X)+ulp, so q^=floor(R) is q or q+1; the exact sign test picks q;
       floor(floor(sqrt(4^k N))/2^k)=floor(sqrt(N)).
"""%('the 128-bit input' if kind=='sqrt' else '(a^2+b^2) mod 2^256','' if kind=='sqrt' else 'only for a=b=0 (2^256 is not a sum of two nonzero squares); ',Q-1,B2-2)); say('done')
