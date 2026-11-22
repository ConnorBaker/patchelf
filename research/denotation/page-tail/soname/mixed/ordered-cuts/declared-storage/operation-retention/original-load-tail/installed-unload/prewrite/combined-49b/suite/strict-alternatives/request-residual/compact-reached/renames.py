"""Compare actual normal rename dispatch including the SET and REMOVE combinations."""
from pathlib import Path
import gzip, hashlib, os, runpy, struct, subprocess as sp, tempfile
parent=Path(__file__).resolve().parent.parent
old=runpy.run_path(str(parent/'replay.py'))
def compare(baseline,trial,sdk):
    results={}
    with tempfile.TemporaryDirectory(prefix='reached-symbols-') as tmp:
        w=Path(tmp);driver=w/'Run.lean';driver.write_text('import Patchelf.Main\n')
        b=bytearray(gzip.decompress(old['SOURCE'].read_bytes()));struct.pack_into('<Q',b,65016,126)
        src=w/'input';src.write_bytes(b)
        for change in ('absent','present'):
            rename=w/'map';rename.write_text(('value' if change=='present' else 'missing')+' replacement\n')
            for label,op in [('standalone',[]),('set',['--set-rpath','/s']),('remove',['--remove-rpath']),('compound',['--set-soname','changed','--set-rpath','/s'])]:
                rec=[]
                for tier in [baseline,trial]:
                    out=w/'out';out.write_bytes(b'SENT')
                    p=sp.run([sdk/'lean','--run',driver,*op,'--rename-dynamic-symbols',rename,'--output',out,src],capture_output=True,env={**os.environ,'LEAN_PATH':str(tier)})
                    bits=out.read_bytes();assert p.returncode==0 or bits==b'SENT'
                    rec.append(dict(rc=p.returncode,stderr=p.stderr.decode().replace(str(w),'$TMP'),stdout=p.stdout.decode(),sha=hashlib.sha256(bits).hexdigest()))
                assert rec[0]==rec[1],(label,change,rec)
                results[label+' '+change]=rec[0]
        assert src.read_bytes()==b
    return results
if __name__=='__main__':
    import json,sys
    print(json.dumps(compare(*(Path(x).resolve() for x in sys.argv[1:])),indent=2))
