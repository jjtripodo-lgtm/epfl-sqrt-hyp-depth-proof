"""Regression test for the checker gap closed on 21 Dec 2026.  A prefix segment reaching column 0 has carry-in 0, so any further
carry terms must be the neutral (0,1),0.  The first version of seg_paths did not require that.
usage: test_checker.py check_circuit.py"""
import sys,re
from collections import defaultdict
src=open(sys.argv[1]).read(); body=src[src.index('def seg_paths('):src.index('defs={}')]; ns={}; exec(body,ns); f=ns['seg_paths']
class A: gp=defaultdict(dict); carry=defaultdict(set)
A.gp[3][(10,12)]={0}; A.carry[0].add(0); A.gp[7][(20,22)]={4}; A.carry[4].add(30)
cases=[('segment 3..0, neutral tail',4,(10,12,0,1,0),True),('segment 3..0 plus a stray term',4,(10,12,0,1,14),False),('segment 3..0 plus a stray segment',4,(10,12,16,18,0),False),
       ('7..4 then known carry',8,(20,22,0,1,30),True),('7..4 then unknown carry',8,(20,22,0,1,32),False),('7..4 then 3..0',8,(20,22,10,12,0),True)]
bad=0
for n,i,t,w in cases:
    g=bool(f(A,i,t)); bad+=g!=w; print('ok  ' if g==w else 'FAIL',n,'->',g)
# loss range of a Booth row cut at column lo, against every row of up to 5 bits (an earlier version ignored a dropped sign bit)
from fractions import Fraction as Fr
body=src[src.index('def row_loss('):src.index('def booth_digits(')]; ns={'Fr':Fr}; exec(body,ns); g=ns['row_loss']; n=0
for L in range(1,6):
    for r in (-3,0):
        for lo in range(r+1,r+L+3):
            a,b=g(r+L-1,lo); seen=set()
            for v in range(1<<L):
                for neg in (0,1): seen.add(sum((-1 if j==L-1 else 1)*(v>>j&1)*Fr(2)**(r+j) for j in range(L) if r+j<lo)+neg*Fr(2)**r)
            n+=1
            if not(a<=min(seen) and max(seen)<=b and (r+L-1>=lo or min(seen)<0)): bad+=1; print('FAIL row_loss',L,r,lo)
print('ok   row_loss on',n,'row shapes')
sys.exit(bad>0)
