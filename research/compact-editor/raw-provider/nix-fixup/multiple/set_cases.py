"""Recover the earlier fitting SET consumers, including its privately enrolled suffix."""
from pathlib import Path
import importlib.util,shutil,struct,subprocess as sp,sys

here=Path(__file__).resolve().parent
q=here.parents[2]/'shared-path-inventory/fitting-private/acquisition/publication/query-locality/package.py'
spec=importlib.util.spec_from_file_location('fits',q); pkg=importlib.util.module_from_spec(spec);spec.loader.exec_module(pkg)
root=Path(sys.argv[1]).resolve()
root.mkdir()
controls=[(label,req,src,expect) for label,req,src,expect,_ in pkg.sources(root)]
shutil.copytree(root/'new',root/'other')
for label,delta,name in [('first',0,'new'),('subscribed',8,'new'),('equal-byte',8,'other')]:
    src=root/(label+'.so')
    pkg.fit.build(root,src,0,False,True)
    _,va,_,_=pkg.fit.facts(src.read_bytes())
    pkg.fit.build(root,src,va+delta,False,True)
    assert pkg.fit.guest(src)==(17,36 if delta==0 else 111)
    controls.append((label,'$ORIGIN/'+name,src,None))
source=root/'bound.so'
# The enrolled symbol starts eight bytes into the original RUNPATH. A seven-byte
# assignment can retain it; the next character would overlap its first byte.
base=bytearray(source.read_bytes())
_,sections=pkg.fit.sections(base)
pool,sym=sections['.dynstr'],sections['.symtab']
pos=base.index(pkg.fit.OLD.encode()+b'\0',pool[4],pool[4]+pool[5])
struct.pack_into('<I',base,sym[4]+24,pos+8-pool[4])
src=root/'suffix.so';src.write_bytes(base)
for label,inp,req in [('suffix',src,'$ORIGIN'),('occupied',src,'$ORIGIN/new'),('unchanged',source,pkg.fit.OLD),
                       ('literal',source,'@file'),('oversize',source,'$ORIGIN/'+'a'*80)]:
    controls.append((label,req,inp,None))
dst=root/'stripped.so';sp.run(['strip','--strip-debug','-o',dst,source],check=True)
controls.append(('stripped',pkg.fit.NEW,dst,None))
for label,req,src,expect in controls:
    out=root/(label+'.actual');p=sp.run([sys.argv[2],'--set-rpath',req,'--output',out,src],capture_output=True)
    if expect is not None: assert p.returncode==0 and out.read_bytes()==expect and pkg.fit.guest(out)==(29,36)
    if label in ('suffix','stripped'): assert p.returncode==0 and pkg.fit.guest(out)==(29,36)
    with (root/'set-inputs').open('a') as h: print(label,src,req,out if p.returncode==0 else '-',sep='\t',file=h)
