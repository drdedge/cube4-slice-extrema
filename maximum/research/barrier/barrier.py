"""Exact convolution replay of the degree-eight exterior bound.

H = S - 13 T² and G = 3367 S - 25000 H. For a unit normal,
H,G ≥ 0 means 0 ≤ 1/13 - T² ≤ 259/25000.
At each retained leaf either H or G is strictly negative throughout
the nonzero cone, or den P - H Q - G R has nonnegative coefficients.
Q and R are nonnegative sextics in the five ray coefficients.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'minimum'))
from mincones import *
def plus(x,y,a=1,b=1): return diff(x,y,a,-b)
def polys(v,signs):
 a,b,c,d,t=map(lin,zip(*v))
 S=plus(plus(mul(a,a),mul(b,b)),plus(mul(c,c),mul(d,d)))
 H=diff(S,mul(t,t),1,13)
 G=diff(S,H,259*13,25000)
 K=diff(S,H,13,6)
 A=diff(S,H,32*13,169)
 B=diff(mul(K,A),mul(H,H),1,864)
 N={}
 for s in signs:
  f=lin([dot(u,s) for u in v]);N=diff(N,mul(f,mul(f,f)),1,-m.prod(s))
 abcd=mul(mul(a,b),mul(c,d))
 P=diff(mul(B,abcd),mul(mul(K,S),mul(t,N)),1,26)
 return P,H,G
def children(v,i,j,r,t):
 assert 0<=i<j<5 and r>0 and t>0
 w=norm(tuple(r*a+t*b for a,b in zip(v[i],v[j])))
 return [v[:k]+[w]+v[k+1:] for k in [i,j]]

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
 trees=json.loads(Path(__file__).with_name('barrier.json').read_text())
 assert len(trees)==len(roots)==18
 assert [i for i,t in enumerate(trees) if t is None]==[12,17]
 n=sum(verify(v,s,node) for (v,s),node in zip(roots,trees) if node)
 assert n==83
 print(n,"leaves verified for the degree-eight bound")
 return trees

if __name__=="__main__":check()
