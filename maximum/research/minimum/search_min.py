from mincones import *
D=list(C(range(5),4))
def net(p):return [p.get(k,0)*m.prod(m.factorial(k.count(i)) for i in set(k)) for k in D]
import numpy as np
import sympy as sp
import json
from pathlib import Path
from scipy.optimize import linprog
D2=list(C(range(5),2))

def lp(V,P,H,cd):
 keys=[k for k in D2 if cd[k]]
 rows=[]
 for h in H:
  mat=[net(mul(h,{k:1})) for k in keys]
  rows.extend([[p]+[q[i] for q in mat] for i,p in enumerate(net(P)) if p or any(q[i] for q in mat)])
 if not rows:raise ValueError('empty LP')
 A=np.array(rows,dtype=float)
 scale=max(abs(A[:,0]))/max(abs(A[:,1:]).ravel()) if mat else 1
 if not mat or not scale:return False
 A[:,1:]*=scale
 A/=np.max(abs(A),axis=1)[:,None]
 res=linprog([0]*len(mat)+[-1],np.column_stack([A[:,1:],np.ones(len(A))]),A[:,0],bounds=[(None,None)]*len(mat)+[(0,1)],method='highs')
 if not res.success:return False
 den=10**8
 nums=[round(x*scale*den) for x in res.x[:-1]]
 if all(row[0]*den>=sum(x*y for x,y in zip(row[1:],nums)) for row in rows):
  # Move the multiplier from the barycentric basis to ambient coordinates.
  inv=sp.Matrix(V).inv()
  coeff=sp.zeros(5)
  for key,val in zip([k for k in D2 if cd[k]],nums):coeff[key]=-val
  ambient=inv*coeff*inv.T
  factor=m.lcm(*(int(x.q) for x in ambient))
  return [den*factor]+[int(x*factor) for x in ambient]

 return False

def check(v,s,depth=0):
 P,H,cd=forms(v,s)
 if min(net(P))>=0:return [1]+[0]*25
 a=lin([x[0] for x in v])
 hs=[n for h in H for n in net(mul(h,mul(a,a)))]
 if min(hs)>0 or max(hs)<0:return [0,1 if min(hs)>0 else -1]+[0]*24
 ans=lp(v,P,H,cd)
 if ans:return ans
 assert depth<22
 i,j=max(E,key=lambda e:sum((a-b)**2 for a,b in zip(v[e[0]],v[e[1]])))
 W=[tuple(2*a for a in u) for u in v];w=tuple(a+b for a,b in zip(v[i],v[j]))
 return [i,j]+[check(W[:a]+[w]+W[a+1:],s,depth+1) for a in (i,j)]

def run(v,s):
 L=m.lcm(*(u[0] for u in v))
 return check([tuple(x*(L//u[0]) for x in u) for u in v],s)

out=[None if i in (0,11,17) else run(v,s) for i,(v,s) in enumerate(roots)]
Path('mincover.json').write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='ascii')
