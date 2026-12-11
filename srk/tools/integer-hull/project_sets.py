"""Exact integer projection for the pilot. Output contains only coefficients."""
import ctypes as c,itertools,sys,os
from pathlib import Path
from factor_ast import compile_factor
lib=c.CDLL('libisl.so.23');ptr=c.c_void_p
def bind(n,r,*args):
 f=getattr(lib,n);f.argtypes=args;f.restype=r;return f
ctx=bind('isl_ctx_alloc',ptr)()
bind('isl_ctx_set_max_operations',None,ptr,c.c_ulong)(ctx,50000000)
read=bind('isl_set_read_from_str',ptr,ptr,c.c_char_p)
meet=bind('isl_set_intersect',ptr,ptr,ptr)
project=bind('isl_set_project_out',ptr,ptr,c.c_int,c.c_uint,c.c_uint)
idx=bind('isl_set_find_dim_by_name',c.c_int,ptr,c.c_int,c.c_char_p)
num=bind('isl_set_n_basic_set',c.c_int,ptr)
coalesce=bind('isl_set_coalesce',ptr,ptr)
def check(s):
 if not s or num(s)>800:raise ValueError('size')
 return s
def quantify(lines):
 units=[];remain=set()
 for line in lines:
  vs,body=line.split('\t'); vs=set(vs.split());remain.update(v for v in vs if v.startswith('v'))
  ast=('['+','.join(sorted(vs))+'] -> { [] : '+body+' }').encode()
  if len(ast)>3600:
   lift=bind('isl_set_copy',ptr,ptr)
   union=bind('isl_set_union',ptr,ptr,ptr)
   neg=bind('isl_set_complement',ptr,ptr)
   s=compile_factor(vs,body,(lambda text: read(ctx,text),lift,meet,union,neg,coalesce,num,check))
  else:s=read(ctx,ast)
  if not s or num(s)>800:raise ValueError(('factor',len(ast),num(s) if s else None,ast[:130]))
  units.append((vs,s,num(s)))
 if not units:raise ValueError('empty input')
 while remain:
  def bucket(x):
   rows=[a for a in units if x in a[0]];support=set().union(*(a[0] for a in rows));cpl=sum(a[2]>1 for a in rows)
   return ((len(support)+5*cpl,cpl,len(rows),x),rows,support)
  (_,_,_,x),rows,support=min(map(bucket,remain),key=lambda r:r[0])
  units=[a for a in units if x not in a[0]];remain.remove(x)
  rows.sort(key=lambda a:(a[2],len(a[0])));s=rows[0][1]
  for _,t,_ in rows[1:]:s=check(meet(s,t))
  i=idx(s,1,x.encode());assert i>=0
  s=check(coalesce(project(s,1,i,1)));units.append((support-{x},s,num(s)))
 units.sort(key=lambda a:a[2]);s=units[0][1]
 for _,t,_ in units[1:]:s=check(meet(s,t))
 return check(coalesce(s))
def output(s,n):
 bl=bind('isl_set_get_basic_set_list',ptr,ptr)(s)
 nth=bind('isl_basic_set_list_get_at',ptr,ptr,c.c_int)
 dim=bind('isl_basic_set_dim',c.c_int,ptr,c.c_int)
 name=bind('isl_basic_set_get_dim_name',c.c_char_p,ptr,c.c_int,c.c_uint)
 clist=bind('isl_basic_set_get_constraint_list',ptr,ptr)
 clen=bind('isl_constraint_list_n_constraint',c.c_int,ptr)
 con=bind('isl_constraint_list_get_at',ptr,ptr,c.c_int)
 const=bind('isl_constraint_get_constant_val',ptr,ptr)
 coeff=bind('isl_constraint_get_coefficient_val',ptr,ptr,c.c_int,c.c_int)
 val=bind('isl_val_to_str',c.c_char_p,ptr)
 iseq=bind('isl_constraint_is_equality',c.c_int,ptr)
 empty=bind('isl_basic_set_is_empty',c.c_int,ptr)
 pieces=[]
 for i in range(num(s)):
  b=nth(bl,i);e=empty(b)
  if e<0:raise ValueError('inconclusive emptiness')
  if not e:pieces.append(b)
 yield str(len(pieces))
 for b in pieces:
  if dim(b,4)!=0:raise ValueError('residual division')
  cl=clist(b);yield str(clen(cl))
  ids=[int(name(b,1,j)[1:]) for j in range(dim(b,1))]
  assert all(0<=j<n for j in ids)
  for k in range(clen(cl)):
   row=con(cl,k);v=['0']*n
   for j,pos in enumerate(ids):v[pos]=val(coeff(row,1,j)).decode()
   yield ' '.join([str(iseq(row)),val(const(row)).decode(),*v])
if __name__=='__main__':
 lines=Path(sys.argv[1]).read_text().splitlines();n=int(lines.pop(0))
 here=Path(__file__).resolve().parent

 r=list(output(quantify(lines),n));Path(sys.argv[2]).write_text('\n'.join(r)+'\n')
