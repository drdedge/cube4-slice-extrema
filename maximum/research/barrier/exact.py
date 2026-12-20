"""Optional search. Run inside a scratch directory with NumPy, SciPy and SymPy.

The floating-point LP identifies an active basis. Solve those equalities
over the rationals, then check every row by integer arithmetic. Insert
both tie rays and split along the tangent plane of H at each before
subdividing further. Near (2,2,2,1,1), split a negative quadratic term
in the remaining four coordinates before using longest edges.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from barrier import *
import numpy as np
from scipy.linalg import qr
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
D=list(C(range(5),8));I={k:i for i,k in enumerate(D)}
L=list(C(range(5),6))
M={k:[I[tuple(sorted(k+l))] for l in L] for k in C(range(5),2)}
def lp(p,h,g):
 if min(p.values())>=0:return [1,[],[]]
 A=np.array([p.get(i,0) for i in D],dtype=float)
 matrices=[]
 for f in [h,g]:
  matrices.append(coo_matrix(([f[k] for k in M for l in L],([i for k in M for i in M[k]],list(range(len(L)))*len(M))),shape=(len(D),len(L))).toarray())
 B=np.hstack(matrices)
 obj=np.ones(2*len(L))
 res=linprog(obj,B,A,bounds=(0,None))
 if not res.success:return False
 active=np.where(res.x>0)[0]
 eq=np.where(res.slack==0)[0]
 sub=B[eq][:,active]
 order=qr(sub.T,pivoting=True,mode='economic')[2]
 ii=eq[order[:len(active)]]
 n=len(L)
 def entry(i,j):
  key=list(D[i])
  for item in L[j%n]:
   if item not in key:return 0
   key.remove(item)
  return (g if j>=n else h).get(tuple(key),0)
 coeff=sp.Matrix([[entry(i,j) for j in active] for i in ii])
 rhs=sp.Matrix([p.get(D[i],0) for i in ii])
 try:
  val=coeff.inv(method='DM')*rhs
 except Exception as e:
  print('singular',e);return False
 den=m.lcm(*(int(x.q) for x in val))
 sol=[int(x*den) for x in val]
 if min(sol)<0:return False
 if any(p.get(D[i],0)*den < sum(entry(i,j)*x for j,x in zip(active,sol)) for i in range(len(D))):
  print('bad LP');return False
 print('valid',len(active),den.bit_length(),flush=True)
 return [den]+[[(L[j%n],val) for j,val in zip(active,sol) if j//n==b and val] for b in [0,1]]

def edge(v,s,i,j,r,t,recurse):
 return ["edge",i,j,r,t]+[recurse(w,s) for w in children(v,i,j,r,t)]

ties=[(2,2,2,1,1),(3,2,0,0,1)]
def start(v,s):
 for i,j in E:
  for h,l in [(1,1),(2,1),(1,2)]:
   w=tuple(h*a+l*b for a,b in zip(v[i],v[j]))
   if w in ties:return edge(v,s,i,j,h,l,start)
 return tangent(v,s)

def tangent(v,s):
 for y in ties:
  if y in v:
   f=[sum(a*b for a,b in zip(u,y))-14*u[4] for u in v]
   for i,j in E:
    if f[i]*f[j]<0:return edge(v,s,i,j,abs(f[j]),abs(f[i]),tangent)
 return search(v,s)

def search(v,s,depth=0):
 p,h,g=polys(v,s)
 for k,f in enumerate([h,g]):
  if max(f.values())<0:return ["negative",k]
 cert=lp(p,h,g)
 if cert:return cert
 if depth>=12:raise Exception(v)
 i,j=max(E,key=lambda e:sum((a/v[e[0]][0]-b/v[e[1]][0])**2 for a,b in zip(v[e[0]],v[e[1]])))
 if ties[0] in v:
  t=v.index(ties[0])
  pairs=[(l,r) for l,r in E if t!=l and t!=r and p[tuple(sorted((l,r)+(t,)*6))]<0]
  if pairs:i,j=pairs[0]
 return edge(v,s,i,j,v[j][0],v[i][0],lambda x,y:search(x,y,depth+1))

if __name__=="__main__":
 trees=[None if i in [12,17] else start(v,s) for i,(v,s) in enumerate(roots)]
 assert sum(verify(v,s,node) for (v,s),node in zip(roots,trees) if node)==83
 Path("barrier.json").write_bytes((json.dumps(trees,separators=(',',':'))+'\n').encode())
