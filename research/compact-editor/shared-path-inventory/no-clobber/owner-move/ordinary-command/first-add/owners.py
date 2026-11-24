"""Reuse the linked cache and split-pool package controls with a first ADD file action."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess as sp,sys
def run(*args):return sp.run(args,capture_output=True,text=True)
if len(sys.argv)>1 and sys.argv[1]=='--wrap':
    tool=Path(sys.argv[2]);args=sys.argv[3:]
    if '--set-rpath' in args:
        op=args.index('--set-rpath');out=args.index('--output')+1
        with TemporaryDirectory(prefix='patchelf-first-add-output-') as tmp:
            d=Path(tmp);src=Path(args[-1])
            for value in [args[op+1],'']:
                rows=[]
                for kind in ['add','set']:
                    other=list(args);other[op]='--'+kind+'-rpath';other[op+1]=value;f=d/kind;other[out]=str(f)
                    result=run(tool,*other);rows.append((result.returncode,f.read_bytes() if f.exists() else None))
                    if not result.returncode and not value:
                        taginfo=run('readelf','-Wd',f).stdout
                        assert '(RUNPATH)' not in taginfo and '(RPATH)' not in taginfo
                        if os.environ['FIRST_ADD_KIND']=='cache':
                            from struct import unpack_from
                            def note(b):
                                st=unpack_from('<Q',b,40)[0];n,ni=unpack_from('<HH',b,60)
                                ss=[unpack_from('<II4Q2I2Q',b,st+64*i) for i in range(n)];p=ss[ni][4]
                                return next((slice(s[4],s[4]+s[5]) for s in ss if b[p+s[0]:].split(b'\0',1)[0]==b'.note.nixos.ldcache'),None)
                            b=f.read_bytes();old=note(src.read_bytes());assert old and note(b) is None and not any(b[old])
                with open(os.environ['FIRST_ADD_LOG'],'a') as log:print(os.environ['FIRST_ADD_KIND'],tool.name,repr(value),rows[0][0],rows[1][0],'identical',rows[0]==rows[1],file=log)
                if tool.name!='frozen':assert rows[0]==rows[1]
        args[op]='--add-rpath'
    os.execv(tool,[tool,*args])
repo,ref,base,proposed=map(lambda arg:Path(arg).resolve(),sys.argv[1:])
prior=Path(os.environ.get('FIRST_ADD_PARENT',Path(__file__).resolve().parent.parent))
with TemporaryDirectory(prefix='patchelf-first-add-controls-') as tmp:
    d=Path(tmp);ws=[]
    for i,tool in enumerate([ref,base,proposed]):
        import shlex
        wrapper=d/f'tool{i}';wrapper.write_text('#!/bin/sh\nexec '+shlex.join([sys.executable,str(Path(__file__).resolve()),'--wrap',str(tool)])+' "$@"\n');wrapper.chmod(0o755);ws.append(wrapper)
    log=d/'log';os.environ['FIRST_ADD_LOG']=str(log);os.environ['FIRST_ADD_KIND']='cache'
    sp.run([sys.executable,prior/'cache-first.py',*ws],check=True)
    os.environ['FIRST_ADD_KIND']='split'
    sp.run([sys.executable,prior/'separate.py',repo,ws[-1]],check=True)
    print(log.read_text())
