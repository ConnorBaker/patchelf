from independent import original
import gzip,subprocess,sys,tempfile
from pathlib import Path
repo,lean,editor=sys.argv[1:]
blob='c72091d75:research/production-cli-parity/foreign-official-mips-pages/mode-only/native-799efe3a/fixtures/free.elf.gz'
free=gzip.decompress(subprocess.check_output(['git','-C',repo,'show',blob]))
with tempfile.TemporaryDirectory() as d:
    t=Path(d)
    for tag in (15,29):
        buffers=[]
        for ty in ('interleaved','different-name'):
            src=t/(ty+'-source'); dst=t/(ty+'-output')
            src.write_bytes(original(free,ty)[0])
            subprocess.run([editor,*(['--force-rpath'] if tag==15 else []),'--set-rpath','/nonexistent','--output',dst,src],check=True)
            buffers.append((src,dst))
        for i,(src,_) in enumerate(buffers):
            for j,(_,dst) in enumerate(buffers):
                s=subprocess.check_output([lean,'-DwarningAsError=true','--run',Path(__file__).with_name('Effects.lean'),src,dst,str(tag)]).decode().strip()
                expected='true' if i==j else 'false'
                assert s.endswith('pure='+expected+', published='+expected),s
                print(tag,src.name,dst.name,s)
