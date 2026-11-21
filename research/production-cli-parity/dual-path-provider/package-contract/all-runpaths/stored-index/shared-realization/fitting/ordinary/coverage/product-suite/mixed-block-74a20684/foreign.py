"""Run historical ELF32 object-owner discriminators against two normal editors and the candidate reader."""
import argparse, gzip, hashlib, json, os, runpy, struct, subprocess, sys, tempfile
from pathlib import Path

def sha(b):
    return hashlib.sha256(b).hexdigest()

def run(a):
    return subprocess.run(a, capture_output=True, text=True)

def main():
    p=argparse.ArgumentParser()
    for key in ('repo','selected','candidate','lean','report'):
        p.add_argument('--'+key, required=True, type=Path)
    x=p.parse_args()
    q=x.repo/'research/production-cli-parity/foreign-official-mips-pages'
    with tempfile.TemporaryDirectory() as folder:
        w=Path(folder)
        runpy.run_path(str(q/'osabi-path/nonmips/composed-i386/on-d9e9/cases.py'))['sources'](w)
        b=bytearray(gzip.decompress((q/'version-filename-origin/source.gz').read_bytes()))
        b[772:780]=bytes.fromhex('01000000cd000000')
        assert sha(b)=='763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea'
        (w/'free').write_bytes(b)
        subprocess.run([sys.executable,q/'same-spelling-mode/virtual-readback/object-support/object_fixture.py',w/'free',w],check=True)
        shoff=struct.unpack_from('<I',b,32)[0]
        stride,count=struct.unpack_from('<HH',b,46)
        dyn=next(row for row in (struct.unpack_from('<10I',b,shoff+i*stride) for i in range(count)) if row[1]==6)
        off=next(i for i in range(dyn[4],dyn[4]+dyn[5],8) if struct.unpack_from('<I',b,i)[0]==15)
        report={}
        for abi,name,offset,value,equal in [('i386','object7',7,3,False),('i386','object8',7,3,True),
                ('mips','object-low.elf',off,29,False),('mips','object-high.elf',off,29,True)]:
            src=w/name
            obs=run([x.lean,'--run',Path(__file__).with_name('Foreign.lean'),abi,src,str(offset),str(value),'equal' if equal else 'changed'])
            if obs.returncode: raise RuntimeError(obs.stdout+obs.stderr)
            record=dict(original=sha(src.read_bytes()),offset=offset,newValue=value,lower=obs.stdout.strip(),commands={})
            for mode in ('ordinary','forced'):
                args=(['--set-os-abi','linux'] if abi=='i386' else [])+(['--force-rpath'] if mode=='forced' else [])+['--set-rpath','$ORIGIN/libs' if abi=='i386' else '/nonexistent']
                pair=[]
                for editor in [x.selected,x.candidate]:
                    out=w/'output'
                    out.write_bytes(b'sentinel');out.chmod(0o640)
                    prior=out.stat()
                    cp=run([editor,*args,'--output',out,src])
                    if cp.returncode:
                        assert out.read_bytes()==b'sentinel' and out.stat().st_mode==prior.st_mode and out.stat().st_mtime_ns==prior.st_mtime_ns
                    assert sha(src.read_bytes())==record['original']
                    pair.append(dict(status=cp.returncode,stdout=cp.stdout,stderr=cp.stderr,sha=sha(out.read_bytes())))
                assert pair[0]==pair[1],(name,mode,pair)
                record['commands'][mode]=dict(args=args,selected=pair[0],candidate=pair[1])
            report[name]=record
        x.report.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__': main()
