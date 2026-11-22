"""Compare the three source-hashed alternate pool cases at the public command boundary."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

sha=lambda b:hashlib.sha256(b).hexdigest()
def verify(stored,selected,candidate,report):
    previous=stored/'wire-validity/ordinary-599'
    fix=stored.parent/'independent-readers'
    fixture=runpy.run_path(str(fix/'fixture.py'))
    historical=json.loads((previous/'results.json').read_text())['cases']
    with tempfile.TemporaryDirectory() as root:
        pool=Path(root);fixture['generate'](pool)
        subprocess.run([sys.executable,'-B',str(previous.parent/'fixtures.py'),str(fix),str(pool)],check=True)
        original=(pool/'control').read_bytes()
        sections=fixture['sections'](original)
        _,dh,dyn=sections['.dynamic'];_,_,sym=sections['.dynsym']
        start,end=dyn[4],dyn[4]+dyn[5]
        pos=next(i for i in range(start,end,16) if struct.unpack_from('<Q',original,i)[0]==29)
        for n in ['29','30']:
            data=bytearray((pool/n).read_bytes());struct.pack_into('<I',data,dh+40,sym[6])
            (pool/('same'+n)).write_bytes(data);data[pos:end]=data[pos+16:end]+bytes(16)
            (pool/('new'+n)).write_bytes(data)
        rows={}
        for name in ('same29','new29','new30'):
            src=pool/name;src_hash=sha(src.read_bytes());prior=historical[name]
            assert src_hash==prior['source']
            result=rows[name]=dict(source=src_hash)
            for mode,flags in [('force',['--force-rpath']),('run',[])]:
                pair=result[mode]={}
                for label,editor in [('selected',selected),('candidate',candidate)]:
                    out=pool/'issued';sentinel=b'destination sentinel\n';out.write_bytes(sentinel);out.chmod(0o640)
                    cp=subprocess.run([editor,*flags,'--set-rpath','RIGIN','--output',out,src],capture_output=True)
                    pair[label]=dict(status=cp.returncode,stdout=cp.stdout.decode(),stderr=cp.stderr.decode(),output=sha(out.read_bytes()),sentinel=out.read_bytes()==sentinel,mode=out.stat().st_mode&0o777)
                    v=subprocess.run([editor,'validate',out.name],cwd=pool,capture_output=True)
                    if not cp.returncode:pair[label]['validate']=dict(status=v.returncode,stdout=v.stdout.decode(),stderr=v.stderr.decode())
                    assert cp.returncode==prior[mode]['status'] and sha(src.read_bytes())==src_hash
                    assert pair[label]['sentinel'] if cp.returncode else pair[label]['output']==prior[mode]['output']
                assert pair['selected']==pair['candidate']
        report.write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for key in ('stored','selected','candidate','report'):parser.add_argument(key,type=Path)
    verify(**vars(parser.parse_args()))
