"""Compare first versus subsequent ADD on independent printed and runtime string tables."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess as sp,sys
repo,*tools=map(lambda s:Path(s).resolve(),sys.argv[1:]);sys.path.insert(0,str(repo/'editor/tests'))
from comparison import sections
from named_paths import independent_pool
def run(*args,check=True):return sp.run(args,capture_output=True,check=check,text=True)
with TemporaryDirectory(prefix='patchelf-add-split-') as tmp:
    d=Path(tmp);src=d/'source.so';out=d/'output.so';c=d/'lib.c';lib='libsplitpathprobe.so'
    for directory,ret in [('new-directory',61),('resident',17)]:
        (d/directory).mkdir();c.write_text(f'int provider(void){{return {ret};}}')
        run('cc','-shared','-fPIC',c,'-Wl,-soname,'+lib,'-o',d/directory/lib)
    c.write_text('extern int provider(void);int package_value(void){return provider();}')
    def call(file):
        env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD']}
        r=sp.run([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).package_value())',file],capture_output=True,env=env)
        return int(r.stdout) if r.returncode==0 else None
    for prior in ['', '$ORIGIN/resident']:
        run('cc','-fuse-ld=bfd','-shared','-fPIC',c,'-L'+str(d/'new-directory'),'-l:'+lib,*(['-Wl,-rpath,'+prior] if prior else []),'-o',src)
        raw=src.read_bytes();_,_,ss=sections(raw);dyn=next(s for s in ss if s[1]==6);linked=ss[dyn[6]]
        data=raw[linked[4]:linked[4]+linked[5]];target='$ORIGIN/new-directory'
        for same in [True,False]:
            future=(prior+':' if prior else '')+target;name=future if same else 'x'+future[1:]
            b=independent_pool(raw,data+name.encode()+b'\0',sections);src.write_bytes(b)
            for tool in tools:
                for op in ['add','set']:
                    out.write_bytes(b'sentinel');r=run(tool,'--no-clobber-old-sections','--'+op+'-rpath',target,'--output',out,src,check=False)
                    value=run(tool,'--print-rpath',out).stdout.rstrip('\n') if not r.returncode else None
                    if r.returncode:assert out.read_bytes()==b'sentinel'
                    if not prior and tool==tools[-1]:
                        assert (r.returncode==0)==same and (not same or value==target)
                    if prior and tool==tools[-1] and op=='add':assert r.returncode and 'named path owners differ' in r.stderr
                    called=call(out) if not r.returncode else None
                    if not prior and tool==tools[-1] and same:assert called==61
                    print('split',tool.parent.name if tool.name=='patchelf' else tool.name,'existing',bool(prior),'matches',same,op,r.returncode,repr(value),'provider',called,r.stderr.strip())
