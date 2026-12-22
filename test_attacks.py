"""Hostile-certificate tests.  Every case tries to get a wrong or malformed proof accepted; each must be rejected for the stated reason.
usage: test_attacks.py sqrt.blif sqrt_certificate.json.gz [checker.py]"""
import copy,gzip,json,os,subprocess,sys,tempfile
blif,cert=sys.argv[1:3]; checker=sys.argv[3] if len(sys.argv)>3 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'check_circuit.py')
text=open(blif).read(); base=json.load(gzip.open(cert,'rt'))
def idx(D,kind,ok=lambda e:True): return next(i for i,e in enumerate(D['log']) if e[0]==kind and ok(e))
def swap_outputs(D,t):
    """a genuinely wrong circuit: output pins 0 and 1 exchanged (found by the independent review)"""
    D['outs'][0],D['outs'][1]=D['outs'][1],D['outs'][0]; h,b=t.split('.names',1); b='.names'+b
    return h+b.replace('asqrt[0]\n','@@\n').replace('asqrt[1]\n','asqrt[0]\n').replace('@@\n','asqrt[1]\n')
def second_fin(D,t): D['log'].append(copy.deepcopy(D['log'][idx(D,'fin')])); return t
def late_constant(D,t):
    i=idx(D,'final'); D['log'].insert(i+1,['const',D['log'][i][1],1]); return t
def negative_constant(D,t): i=idx(D,'ppsq'); D['log'].insert(i,['const',D['log'][i][1],-1]); return t
def reused_heap(D,t): i=idx(D,'heap'); D['log'].insert(i+1,copy.deepcopy(D['log'][i])); return t
def fat_product(D,t): e=D['log'][idx(D,'g1')]; e[3]=e[3]+e[3]; return t
def lost_carry(D,t): e=D['log'][idx(D,'comp',lambda e:any(len(z[1])==3 for z in e[2]))]; z=next(z for z in e[2] if len(z[1])==3); z[2]=z[2][:1]; return t
def phantom_literal(D,t): D['log'][idx(D,'g1')][3][0]=-3; return t
def renamed_port(D,t): return t.replace('a[0] a[1] ','a[1] a[0] ',1)
def bias_in_sign_heap(D,t): i=idx(D,'bitsum'); D['log'].insert(i,['const',D['log'][i][1],2]); return t
def self_driven_output(D,t): return t.replace('.end','.names asqrt[0] asqrt[0]\n1 1\n.end')
def buffer_gate(D,t): return t.replace('.end','.names a[0] n99999999\n1 1\n.end')
def form_feed(D,t): return t.replace('.names ','.names\x0c',1)
def second_model(D,t): return t+'.model other\n.end\n'
def short_word(D,t): D['log'][idx(D,'core')][1]['Nb'].pop(); D['norm'].pop(); return t
def flag_as_number(D,t): D['log'][idx(D,'ppsq')][2][1]=2; return t
def segment_wraps(D,t): D['log'][idx(D,'gpraw')][3]=-1; return t
CASES=[(self_driven_output,'double def|buffers and constants'),(buffer_gate,'buffers and constants|net name'),(second_model,'text after .end'),(form_feed,'printable ASCII'),(short_word,'core record'),(flag_as_number,'record shape'),(swap_outputs,'proved outputs are not the circuit outputs'),(second_fin,'exactly one core and one fin'),(reused_heap,'repeated object number'),(renamed_port,'port names or order'),(fat_product,'product group size'),
 (phantom_literal,'record shape'),(lost_carry,'compressor shape'),(segment_wraps,'segment range'),(late_constant,'change to a finished heap'),(negative_constant,'non-negativity|final columns'),(bias_in_sign_heap,'E square|final columns')]
bad=0
with tempfile.TemporaryDirectory() as w:
    for f,why in CASES:
        D=copy.deepcopy(base); t=f(D,text); open(w+'/c.blif','w').write(t); gzip.open(w+'/c.gz','wt',1).write(json.dumps(D))
        r=subprocess.run([sys.executable,checker,'sqrt',w+'/c.blif',w+'/c.gz'],capture_output=True,text=True); out=r.stdout+r.stderr; last=[l for l in out.split('\n') if 'PROOF CHECK FAILED' in l or 'Error' in l]
        acc=r.returncode==0; ok=not acc and any(q in out for q in why.split('|')); bad+=not ok; print('ok  ' if ok else 'FAIL',f.__name__,'->','ACCEPTED' if acc else (last or ['?'])[-1][:90]); sys.stdout.flush()
sys.exit(bad>0)
