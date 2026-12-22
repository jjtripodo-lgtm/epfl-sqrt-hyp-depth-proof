#!/usr/bin/env python3
"""Complete replay: pinned hashes, circuit structure, checker tests, planted faults, both circuit proofs, both official-netlist proofs.
exit 0 = OVERALL: VERIFIED, 1 = failure, 2 = a deliberately partial run (OVERALL: INCOMPLETE).
  --fast         hashes and structure only
  --no-official  everything that needs only the standard library; the official-netlist proofs need python-sat"""
import gzip,hashlib,json,lzma,os,random,subprocess,sys,tempfile,time
here=os.path.dirname(os.path.abspath(__file__)); T0=time.time(); fast='--fast' in sys.argv[1:]; noff='--no-official' in sys.argv[1:]
OFFICIAL={'sqrt':'7c5a28925fb2a6b3f1d0979ceaa93eafabea39fa418ec717e09cb4ff3b882107','hyp':'23796b2510dcf0202947a34538f1e84a9619c3a1a1a72ba0c7b2484844611adc'}
if set(sys.argv[1:])-{'--fast','--no-official'}: sys.exit('unknown option')
WANT={'sqrt':(32,153537,128,64,'ab421d1c78034f01ab2d8ed24e6087fe02aa2f61189d837cb3a3fe2c9bf8abf2'),
      'hyp':(59,284801,256,128,'b245f6cd900a73ed9fdd42402b002b500c8727fd0130daf2b7dc5a1bbf55ed2d')}
def say(s): print('[%4ds] %s'%(time.time()-T0,s)); sys.stdout.flush()
def die(s): say('FAIL: '+s); print('OVERALL: FAILED'); sys.exit(1)
pins=json.load(open(os.path.join(here,'PINNED_FILES.json')))
for f,h in pins.items():
    if hashlib.sha256(open(os.path.join(here,f),'rb').read()).hexdigest()!=h: die('hash of '+f)
say('%d pinned files match'%len(pins))
def structure(text):
    ins=[];outs=[];g={}
    for s in text.split('\n'):
        w=s.split()
        if not w: continue
        if w[0]=='.inputs': ins+=w[1:]
        elif w[0]=='.outputs': outs+=w[1:]
        elif w[0]=='.names':
            if w[-1] in g: die('net defined twice')
            g[w[-1]]=w[1:-1]
    lev={x:0 for x in ins}
    for o in outs:
        st=[o]
        while st:
            u=st[-1]
            if u in lev: st.pop(); continue
            need=[x for x in g[u] if x not in lev]
            if need: st+=need; continue
            lev[u]=1+max(lev[x] for x in g[u]); st.pop()
    k=[len(v) for v in g.values()]
    if len(lev)-len(ins)!=len(g): die('unreachable LUTs')
    if min(k)<2 or max(k)>6: die('fan-in outside 2..6')
    return max(lev[o] for o in outs),len(g),len(ins),len(outs)
def check(c,b,j):
    r=subprocess.run([sys.executable,os.path.join(here,'check_circuit.py'),c,b,j],capture_output=True,text=True); return r.returncode==0 and '\nVERIFIED: ' in r.stdout,r.stdout+r.stderr
def tamper(blif,cert,seed,b2,c2):
    """invert one input of one random LUT, consistently in circuit and certificate, so that only the mathematics can catch it"""
    D=json.load(gzip.open(cert,'rt')); L=open(blif).read().split('\n'); rnd=random.Random(seed)
    last=lambda s: s.split()[-1] if s.startswith('.names') else ''
    pos={int(last(s)[1:]):i for i,s in enumerate(L) if last(s)[:1]=='n' and last(s)[1:].isdigit()}
    v=rnd.choice(sorted(pos)); k=len(D['fan'][v]); j=rnd.randrange(k); t=D['tt'][v]; t=sum(1<<m for m in range(1<<k) if t>>(m^(1<<j))&1); D['tt'][v]=t
    i=pos[v]; e=i+1
    while L[e] and L[e][0]!='.': e+=1
    L[i+1:e]=[''.join(str(m>>q&1) for q in range(k))+' 1' for m in range(1<<k) if t>>m&1]
    open(b2,'w').write('\n'.join(L)); gzip.open(c2,'wt',1).write(json.dumps(D)); return v
with tempfile.TemporaryDirectory() as w:
    B={}
    for c,(lv,n,i,o,h) in WANT.items():
        raw=lzma.open(os.path.join(here,'circuits',c+'_depth_2027.blif.xz')).read(); B[c]=os.path.join(w,c+'.blif')
        if hashlib.sha256(raw).hexdigest()!=h: die(c+' netlist hash')
        if structure(raw.decode())!=(lv,n,i,o): die(c+' structure')
        open(B[c],'wb').write(raw); say('%s: %d levels, %d LUTs, all reachable, fan-in 2..6, SHA-256 matches'%(c,lv,n))
    if fast: print('OVERALL: INCOMPLETE (proofs not run)'); sys.exit(2)
    if subprocess.run([sys.executable,os.path.join(here,'test_checker.py'),os.path.join(here,'check_circuit.py')],capture_output=True).returncode: die('checker self-test')
    say('checker self-tests pass')
    D=json.load(gzip.open(os.path.join(here,'certificates','sqrt_certificate.json.gz'),'rt')); D['outs'][0],D['outs'][1]=D['outs'][1],D['outs'][0]; gzip.open(w+'/t.json.gz','wt',1).write(json.dumps(D))
    h_,b_=open(B['sqrt']).read().split('.names',1); open(w+'/t.blif','w').write(h_+'.names'+b_.replace('asqrt[0]\n','@@\n').replace('asqrt[1]\n','asqrt[0]\n').replace('@@\n','asqrt[1]\n'))
    ok,out=check('sqrt',w+'/t.blif',w+'/t.json.gz')
    if ok or 'proved outputs are not the circuit outputs' not in out: die('exchanged output pins were not rejected')
    say('sqrt: exchanged output pins rejected')
    for c in WANT:
        cert=os.path.join(here,'certificates',c+'_certificate.json.gz'); v=tamper(B[c],cert,2026,w+'/t.blif',w+'/t.json.gz'); ok,out=check(c,w+'/t.blif',w+'/t.json.gz')
        if ok or 'PROOF CHECK FAILED' not in out: die('planted fault in '+c+' was not rejected')
        say('%s: planted fault at LUT n%d rejected'%(c,v))
    for c in WANT:
        ok,out=check(c,B[c],os.path.join(here,'certificates',c+'_certificate.json.gz'))
        if not ok: print(out); die(c+' proof')
        say('%s: PROVED equal to %s for every input'%(c,'floor(sqrt(a))' if c=='sqrt' else 'floor(sqrt((a^2+b^2) mod 2^256))'))
    if noff: print('OVERALL: INCOMPLETE (official-netlist proofs not run)'); sys.exit(2)
    raw=lzma.open(os.path.join(here,'official','sqrt.blif.xz')).read().decode(); h_,b_=raw.split('.names',1); f=os.path.join(w,'swapped.blif')
    b2=b_.replace('asqrt[0]','@@').replace('asqrt[1]','asqrt[0]').replace('@@','asqrt[1]')     # drivers and internal readers alike, so only the two output values change places
    if b2==b_: die('official negative test did not change the file')
    open(f,'w').write(h_+'.names'+b2); r=subprocess.run([sys.executable,os.path.join(here,'check_official.py'),'sqrt',f],capture_output=True,text=True)
    if r.returncode==0 or 'PROOF CHECK FAILED: outputs not equal' not in r.stdout+r.stderr: die('official sqrt with exchanged outputs was not rejected: '+(r.stdout+r.stderr)[-200:])
    say('official sqrt with exchanged outputs rejected')
    for c,h in OFFICIAL.items():
        raw=lzma.open(os.path.join(here,'official',c+'.blif.xz')).read(); f=os.path.join(w,'official_'+c+'.blif')
        if hashlib.sha256(raw).hexdigest()!=h: die('official '+c+' hash')
        open(f,'wb').write(raw); r=subprocess.run([sys.executable,os.path.join(here,'check_official.py'),c,f],capture_output=True,text=True)
        if r.returncode or '\nOFFICIAL VERIFIED: ' not in r.stdout: print(r.stdout+r.stderr); die('official '+c)
        say('%s: official EPFL netlist PROVED to compute the same function, so the two circuits are equivalent'%c)
print('OVERALL: VERIFIED')
