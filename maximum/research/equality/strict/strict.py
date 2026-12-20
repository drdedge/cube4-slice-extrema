"""Replay the strict endpoint certificates by exact integer convolution.

Write S for a²+b²+c²+d², T for the offset and N for the chamber
numerator including its factor T. We work on H = S - 13 T² = 0.
For each leaf we exclude H = 0 or show coefficientwise that

  den * (10000 * (16 abcd - N) S² - abcd * D1 D2) - H(Q - R) >= 0,

where D1 and D2 are squared distances to T(2,2,2,1) and T(3,2,0,0).
Thus for d > 0 the only possible exterior tie has (a,b,c,d) = T(2,2,2,1).
The subdivision leaves the exceptional interior and empty cone separate.
The Lean kernel checks the same inequalities and coverage independently.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"barrier"))
from barrier import *
ties=[(2,2,2,1,1),(3,2,0,0,1)]
def polys(v,signs):
 a,b,c,d,t=map(lin,zip(*v))
 S=plus(plus(mul(a,a),mul(b,b)),plus(mul(c,c),mul(d,d)))
 H=diff(S,mul(t,t),1,13)
 G={i:-c for i,c in H.items()}
 N={}
 for s in signs:
  f=lin([dot(u,s) for u in v]);N=diff(N,mul(f,mul(f,f)),1,-m.prod(s))
 abcd=mul(mul(a,b),mul(c,d))
 P=diff(abcd,mul(t,N),16,1)
 def dist(y):
  r={}
  for z,q in zip((a,b,c,d),y):
   f=diff(z,t,1,q)
   r=plus(r,mul(f,f))
  return r
 P=diff(mul(P,mul(S,S)),mul(abcd,mul(dist(ties[0]),dist(ties[1]))),10000)
 return P,H,G
def verify(v,s,node):
 if node[0]=="edge":
  _,i,j,r,t,l,u=node
  return sum(verify(w,s,b) for w,b in zip(children(v,i,j,r,t),(l,u)))
 p,h,g=polys(v,s)
 if node[0]=="negative":
  assert node[1] in [0,1] and max((h,g)[node[1]].values())<0
 else:
  den,q,r=node
  assert type(den)==int and den>0
  for mult in (q,r):
   assert len({tuple(k) for k,c in mult})==len(mult)
   assert all(type(c)==int and c>0 and len(k)==6 and list(k)==sorted(k) and all(0<=i<5 for i in k) for k,c in mult)
  a=mul(h,{tuple(k):c for k,c in q})
  b=mul(g,{tuple(k):c for k,c in r})
  assert min(diff(p,plus(a,b),den,1).values())>=0
 return 1

def check():
 trees=json.loads(Path(__file__).with_name('strict.json').read_text())
 assert len(trees)==len(roots)==18
 assert [i for i,t in enumerate(trees) if t is None]==[12,17]
 n=sum(verify(v,s,node) for (v,s),node in zip(roots,trees) if node)
 assert n==68
 print(n,"leaves verified for the degree-eight bound")
 return trees

if __name__=="__main__":check()
