"""Replay declared-storage qualification counterexamples on selected and earlier native binaries."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
def digest(data):return hashlib.sha256(data).hexdigest()

def make(path):
    runpy.run_path(str(HERE.parent/'cases.py'))['make'](path)
    for name,width,kind in [('zero',0,17),('function',96,18),('noobjs',96,18),('zero-marker',96,17),
                            ('unregistered-marker',96,17),('zero-sized-sampled',96,17)]:
        b=bytearray((path/'width96').read_bytes())
        b[268]=kind;struct.pack_into('<Q',b,280,width)
        if name in ['unregistered-marker','noobjs']:b[292]=18
        if name=='zero-sized-sampled':struct.pack_into('<Q',b,304,0)
        if name=='zero-marker':b[2048]=0
        (path/name).write_bytes(b)
    for name,start,length in [('tail',176,17),('last',239,1),('strsz43',176,17),('strsz45',176,17)]:
        b=bytearray((path/'width96').read_bytes());struct.pack_into('<HQQ',b,270,8,0x400198+start,length)
        for j in range(start,start+length):b[0x198+j]=(j%31)+128
        if name.startswith('strsz'):struct.pack_into('<Q',b,0x198+7*16+8,int(name[5:]))
        (path/name).write_bytes(b)

def native(root,receipt):
    facts=json.loads(receipt.read_bytes());arc=Path(facts['path'])
    assert digest(arc.read_bytes())==facts['compressedSHA']
    out=root/str(facts['decompressedSHA'])
    with out.open('wb') as f:subprocess.run(['zstd','-dc',arc],stdout=f,check=True)
    assert digest(out.read_bytes())==facts['decompressedSHA']
    out.chmod(0o700)
    return out

def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument('--sdk',type=Path,help='optional Lean bin for the sealed classifier')
    pa.add_argument('--tiers',type=Path,nargs='+')
    a=pa.parse_args()
    obs=json.loads((HERE/'observations.json').read_bytes());final=json.loads((HERE/'final-classifier.json').read_bytes())
    with tempfile.TemporaryDirectory(prefix='patchelf-qualification-review-') as folder:
        work=Path(folder);make(work)
        before=native(work,HERE.parent.parent/'normal-native-92d3438f4/archive-check.json')
        current=native(work,HERE.parent/'normal-native-d11194a45/archive-check.json')
        for count,(key,row) in enumerate(obs.items()):
            name,_=key.split('/');src=work/name
            assert digest(src.read_bytes())==row['sha'],key
            dest=work/f'{count}.published'
            z=subprocess.run([current,'--set-rpath',row['raw'],'--output',dest,src],text=True,capture_output=True)
            assert [z.returncode,z.stderr]==[row['native'],row['error']],key
            assert digest(dest.read_bytes())==row['files']['native']['sha']
            if 'earlier' in row:
                prev=work/f'{count}.previous'
                z=subprocess.run([before,'--set-rpath',row['raw'],'--output',prev,src],text=True,capture_output=True)
                assert [z.returncode,z.stderr.strip(),digest(prev.read_bytes()) if prev.exists() else None]==row['earlier'],key
            if 'process' in row:
                width=17 if name in ['tail','strsz43','strsz45'] else 96
                lookup='import ctypes,sys; lib=ctypes.CDLL(sys.argv[1]);print(bytes((ctypes.c_ubyte*int(sys.argv[2])).in_dll(lib,"_start")).hex(),ctypes.c_ubyte.in_dll(lib,"sampled").value)'
                for kind,path in [('original',src),('emitted',dest)]:
                    path.chmod(0o700);f=row['process'][kind]
                    for tag,args in [('valid',[current,'validate',path]),('printed',[current,'--print-rpath',path]),
                                     ('start',[path]),('glibc',[sys.executable,'-IS','-c',lookup,path,str(width)])]:
                        z=subprocess.run(args,text=True,capture_output=True,timeout=15)
                        assert [z.returncode,z.stdout.strip(),z.stderr.strip()]==f[tag],(key,kind,tag)
            if a.sdk:
                vm=work/f'{count}.vm'
                run=subprocess.check_output([a.sdk.resolve()/'lean','-DwarningAsError=true','--run',HERE/'Challenge.lean',src,row['raw'],vm],
                    env={**os.environ,'LEAN_PATH':':'.join(str(x.resolve()) for x in a.tiers)},text=True)
                assert run.splitlines()==final[key]['probe'] and digest(vm.read_bytes())==final[key]['publicSHA'],key
                alt=Path(str(vm)+'.forecast')
                assert (digest(alt.read_bytes()) if alt.exists() else None)==final[key]['forecastSHA'],key
        print(f'{len(obs)} qualification and command controls verified')
if __name__=='__main__':main()
