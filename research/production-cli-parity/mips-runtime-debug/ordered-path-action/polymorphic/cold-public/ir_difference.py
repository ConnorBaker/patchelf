"""Report every post-link IR difference without declaring the two compilations equal."""
from collections import Counter
def difference(load,entry,left,right):
 a,b=load(left),load(right);names={};seen=set();todo=[(entry,entry)]
 while todo:
  x,y=todo.pop()
  if x in names:
   if names[x]!=y:raise ValueError(("nonconsistent name mapping",x,y))
   continue
  if y in seen:raise ValueError(("duplicate declaration",y))
  names[x]=y;seen.add(y);todo.extend(zip(a[x][1],b[y][1],strict=True))
 if set(names)!=set(a) or seen!=set(b):raise ValueError("unequal reference reachability")
 def rename(x):
  if isinstance(x,list):
   for v in x:rename(v)
  elif isinstance(x,dict):
   for op in ["fap","pap"]:
    if op in x:x[op]["c"]=names[x[op]["c"]]
   for v in x.values():rename(v)
 def changes(x,y,path=()):
  if x==y:return
  if isinstance(x,list) and isinstance(y,list) and len(x)==len(y):
   for i,(l,r) in enumerate(zip(x,y)):yield from changes(l,r,path+(i,))
  elif isinstance(x,dict) and isinstance(y,dict) and set(x)==set(y):
   for k in x:yield from changes(x[k],y[k],path+(k,))
  else:yield (path,x,y)
 result={}
 for x,y in names.items():
  old=a[x][0]
  if "extern" not in old:old["fdecl"]["f"]=y;rename(old["fdecl"]["body"])
  diffs=list(changes(old,b[y][0]))
  if diffs:
   kinds=Counter((str(p[-1]),str(v),str(w)) for p,v,w in diffs)
   result[x]={"paired":y,"differences":[[k,v,w,num] for (k,v,w),num in kinds.items()],"first_path":diffs[0][0]}
 return dict(functions=len(names),internalRenames=sum(x!=y for x,y in names.items()),changedDeclarations=result)
