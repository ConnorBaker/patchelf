"""Link fixed virtual subscribers in prefix padding and two aliases of the former DYNAMIC tag."""
import json,os,runpy,shutil,struct,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from check import HERE,REQ,sha
H=runpy.run_path(str(HERE.parent/'header-reader/replay.py'))


def compare(old,new,w):
    H['h']['sources'](w);shutil.copy2(HERE.parent/'header-reader/main.c',w/'vexe.c');corpus=w/'cases';corpus.mkdir();rows={}
    def link(va):
        (w/'watch.S').write_text(f'.global watched\n.hidden watched\n.type watched,%object\n.set watched,{hex(va)}\n.size watched,1\n.section .note.GNU-stack,"",%progbits\n')
        out=Path('scratch/verdef-relocate/vexe-lld');subprocess.run(['cc','-O0','-no-pie','-fno-pie','-fuse-ld=lld','-rdynamic','-Wl,--version-script=vexe.map','-o',out,'vexe.c','watch.S'],cwd=w,env=H['h']['FIXED'],check=True);return w/out
    src=link(0x200128);raw=src.read_bytes();ps=[struct.unpack_from('<IIQQQQQQ',raw,64+i*56) for i in range(struct.unpack_from('<H',raw,56)[0])];dyn,=[p for p in ps if p[0]==2];pos=next(i for i in range(dyn[2],dyn[2]+dyn[5],16) if struct.unpack_from('<Q',raw,i)[0]==13)
    for k,va in [('pad-same',0x220801),('pad-changed',0x220800),('row-alias',0x200000+pos),('row-active',0x220000+pos)]:
        d=corpus/k;d.mkdir();src=d/'original';shutil.copy2(link(va),src);(d/'path').write_text(REQ);off,val=H['origin'](src,va);rows[k]=dict(va=va,original_file_offset=off,original_value=val,input=sha(src)); proc=subprocess.run([src,str(val)],capture_output=True);assert proc.returncode==0
    sdk=os.environ.get('LEAN_SDK_BIN',str(Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin'))
    for label,b in [('before',old),('ablation',new)]:
        exe=b/'editor/.lake/build/bin/patchelf';env=os.environ|dict(PATH=sdk+':'+os.environ['PATH'],CASES=str(corpus));subprocess.run(['lake','-d','proofs','env','lean',HERE/'Offers.lean'],cwd=b/'editor',env=env,check=True)
        for k,item in rows.items():
            d=corpus/k;dest=d/'app';shutil.copy2(d/'original',dest);r=subprocess.run([exe,'--set-rpath',REQ,dest],capture_output=True);val=item['original_value'];guest=subprocess.run([dest,str(val)],capture_output=True)
            admitted=label=='ablation' and k in ('pad-same','row-alias');assert r.returncode==int(not admitted) and guest.returncode==0,(label,k,r,guest)
            assert sha(dest)!=item['input'] if admitted else sha(dest)==item['input'];offer=sha(d/'offer') if (d/'offer').exists() else None;refusal=(d/'refusal').exists();assert (offer==sha(dest) if admitted else offer is None and refusal),(k,off,refusal)
            item[label]=dict(native=sha(exe),offer=offer,refusal=refusal,exit=r.returncode,published=sha(dest),process=guest.stdout.decode().strip());(d/'offer').unlink(missing_ok=True);(d/'refusal').unlink(missing_ok=True)
    return rows

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-ablate-subscribers-') as t:print(json.dumps(compare(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(t)),indent=2))
