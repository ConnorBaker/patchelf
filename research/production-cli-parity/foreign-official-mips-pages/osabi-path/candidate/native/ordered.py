"""Reopen grouped SET in both argument orders on the original 72 MIPS scenarios."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

stage=Path(sys.argv[1]).resolve()
repo=Path(sys.argv[2]).resolve()
base=repo/'research/production-cli-parity/foreign-official-mips-pages'
packet=base/'osabi-path'
src=(packet/'replay.py').read_text()
context={'__file__':str(packet/'replay.py')}
exec(compile(src.split('p=argparse.ArgumentParser()')[0],str(packet/'replay.py'),'exec'),context)
git,prepare,summary=context['git'],context['prepare'],context['summary']
original=bytearray(gzip.decompress(git('471decca','research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz')))
assert original[772:780]==bytes(8)
original[772:780]=bytes.fromhex('01000000cd000000')
previous=json.load(gzip.open(packet/'native.json.gz'))
results={}
editors={'previous':stage/'previous','candidate':stage/'candidate','cpp':stage/'reference'}
with tempfile.TemporaryDirectory() as temp:
    root=Path(temp);input_file=root/'input';output=root/'out'
    for layout,raw in [('shared',original),('split',prepare['prepare'](original,'split-order'))]:
        for oldabi,target in [(0,'linux'),(3,'sysv'),(0,'sysv'),(3,'linux'),(0,'freebsd'),(9,'sysv'),(9,'freebsd'),(127,'linux'),(0,'unknown-abi')]:
            source=bytearray(raw);source[7]=oldabi;input_file.write_bytes(source)
            for path in ['/nonexistent','.']:
                for force in [False,True]:
                    tag=15 if force else 29;key=f'{layout}/{oldabi}/{target}/{path}/{tag}';source_meaning=summary(source)
                    assert previous[key]['source']==source_meaning
                    case=results[key]={'input':source_meaning}
                    abi=['--set-os-abi',target];edit=(['--force-rpath'] if force else [])+['--set-rpath',path]
                    for who,binary in editors.items():
                        observed=[]
                        for args in (abi+edit,edit+abi):
                            output.write_bytes(b'sentinel');output.chmod(0o640)
                            result=subprocess.run([binary,*args,'--output',output,input_file],capture_output=True)
                            data=output.read_bytes();reading={'status':result.returncode,'stdout':result.stdout.decode(),'stderr':result.stderr.decode()}
                            if result.returncode:
                                reading['destinationUnchanged']=data==b'sentinel'
                                assert reading['destinationUnchanged'] and (output.stat().st_mode&511)==0o640
                            else:reading['out']=summary(data)
                            assert bytes(source)==input_file.read_bytes()
                            observed.append(reading)
                        assert observed[0]==observed[1]
                        if who!='candidate':
                            assert observed[0]==previous[key]['cpp' if who=='cpp' else 'lean']['group'],(who,key,observed)
                        expectedabi={'linux':3,'sysv':0,'freebsd':9}.get(target)
                        reading=observed[0];out=reading.get('out')
                        if out:
                            reading['requestedRoles']=out['abi']==expectedabi and all(out['roles'][r]==[[tag,path] if k in (15,29) else [k,n]for k,n in rows] for r,rows in source_meaning['roles'].items())
                        case[who]=reading
(stage/'ordered.json.gz').write_bytes(gzip.compress((json.dumps(results,indent=2,sort_keys=True)+'\n').encode(),mtime=0))
