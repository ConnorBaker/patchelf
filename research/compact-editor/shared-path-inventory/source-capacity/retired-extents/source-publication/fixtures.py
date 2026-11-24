"""Use the original GNU extent test's acquisition, then run clean dependency clients."""
from pathlib import Path
import ast
import hashlib
import runpy
import struct
import subprocess
import sys
import shutil

here=Path(__file__).resolve().parent
source=here.parent/'replay.py'
assert hashlib.sha256(source.read_bytes()).hexdigest() == '2148aa5cc4ec3546eb64a4acd57f98d7c0bff077d75ba3728c92390fcaea9f37'
inventory=runpy.run_path(str(here.parent.parent.parent/'replay.py'))
work=Path(sys.argv[2]).resolve()
tool=Path(sys.argv[3]).resolve()
def run(*args,**opts):return subprocess.check_output(args,**opts)
if sys.argv[1]=='prepare':
    work.mkdir(exist_ok=True)
    tree=ast.parse(source.read_text())
    for name,marker in [('inventory_cases','for label, tool'),('fallback_cases','for tool, result')]:
        fn=next(x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name==name)
        loop=next(x for x in fn.body if isinstance(x,ast.For))
        # Both original fixtures write a fresh before.so immediately before testing editors.
        idx=next(i for i,row in enumerate(loop.body) if ast.unparse(row).startswith(marker) or
                 (isinstance(row,ast.For) and ast.unparse(row.target) in ('(label, tool)','(tool, result)')))
        out='f"original-{width}.so"' if name=='inventory_cases' else 'f"original-shadow-{int(shadow)}.so"'
        loop.body[idx:]=ast.parse('shutil.copyfile(before,work/'+out+')').body
        ctx=dict(shutil=shutil,struct=struct,here=here.parent,root=inventory['ROOT'],inventory=inventory,run=run,name=inventory['NAME'])
        exec(compile(ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[])),str(source),'exec'),ctx)
        ctx[name](work)
    def library(out,body,*opts):
        run('cc','-fuse-ld=bfd','-shared','-fPIC','-nostdlib','-x','c','-','-x','none','-Wl,--build-id=none',*opts,'-o',out,input=body.encode())
    for folder,val in [('old',31),('new',79)]:
        (work/folder).mkdir()
        library(work/folder/'libpeer.so',f'int peer(void){{return {val};}}','-Wl,-soname,libpeer.so')
    library(work/'provider.so','extern int peer(void); int value(void){return peer();}',
            '-Wl,--disable-new-dtags,-rpath,$ORIGIN/old','-L'+str(work/'old'),'-Wl,--no-as-needed','-lpeer')
else:
    def guest(file,fn):
        return int(run(sys.executable,'-c','import ctypes,sys;print(getattr(ctypes.CDLL(sys.argv[1]),sys.argv[2])())',file,fn))
    for label,match,expected in [('0',False,0),('4',False,2037604193),('14',True,2037604193),('shadow-0',False,0),('shadow-1',True,0)]:
        src=work/f'original-{label}.so'
        dst=work/'out.so'
        shutil.copyfile(src,dst)
        target='z'*55 if label.startswith('shadow') else inventory['LONG']
        assert run(tool,'--set-rpath',target,dst)==b''
        assert run(tool,'--print-rpath',dst)==target.encode()+b'\n'
        stage=Path(str(src)+'.stage').read_bytes()
        out=dst.read_bytes()
        assert (stage==out)==match and guest(src,'foo')==guest(dst,'foo')==expected
        print(label,'first stage == published',match,'different bytes',sum(a!=b for a,b in zip(stage,out)))
    consumer=work/'provider.so';out=work/'out-provider.so';shutil.copyfile(consumer,out)
    assert guest(consumer,'value')==31
    assert run(tool,'--set-rpath','$ORIGIN/new',out)==b'' and guest(out,'value')==79
    assert run(tool,'--print-rpath',out)==b'$ORIGIN/new\n'
    (work/'new/libpeer.so').rename(work/'new/libpeer-away.so')
    assert subprocess.run([sys.executable,'-c','import ctypes,sys;ctypes.CDLL(sys.argv[1])',str(out)],capture_output=True).returncode
    print('provider',31,79,'withdrawn provider prevents loading')
