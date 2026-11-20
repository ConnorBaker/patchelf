"""Run the original evaluator, ordinary flags, native section gates and program for each source."""
import argparse, hashlib, json, os, struct, subprocess
from pathlib import Path

p = argparse.ArgumentParser()
for key in ('inputs','out','cli','lean','gates','witness'):
    p.add_argument('--' + key,type=Path,required=True)
p.add_argument("--decoy", action="store_true")
a=p.parse_args()
a.out.mkdir(exist_ok=False)
def run(cmd):
    r=subprocess.run(cmd,capture_output=True,timeout=80)
    return [r.returncode,r.stdout.decode(errors='replace').strip(),r.stderr.decode(errors='replace').strip()]
def digest(data): return hashlib.sha256(data).hexdigest()
src=(a.inputs/'baseline').read_bytes()
assert digest(src).startswith('c50dec14')
sht=struct.unpack_from('<Q',src,40)[0]
shnum=struct.unpack_from('<H',src,60)[0]
if a.decoy:
    text='GLIBCXX_3.4.32'
    index=src[2016:3719].index(text.encode()+bytes(1))
    sizes={}
    for bound in [index,index+1]:
        b=bytearray(src)
        row=sht+26*64
        struct.pack_into('<Q',b,64984,index)
        name=struct.unpack_from('<I',b,row)[0]+65680
        assert b[name:name+14]==b'.gnu_debuglink'
        b[name:name+8]=b'.dynstr'+bytes(1)
        struct.pack_into('<I',b,row+4,3)
        struct.pack_into('<QQ',b,row+24,11000,bound)
        assert not any(b[11000:11000+bound])
        sizes['decoy-'+str(bound)]=b
else:
    text="libc.so.6"
    sizes={'baseline':src,'growth-15':(a.inputs/'growth-15').read_bytes(),'growth-16':(a.inputs/'growth-16').read_bytes()}
    for label,point in [('zero-growth-15',65007),('zero-growth-16',65008),('zero-table-edge',sht),('zero-table-interior',sht+1),('zero-table-end',sht+64*shnum)]:
        b=bytearray(src)
        struct.pack_into('<QQ',b,sht+64*26+24,point,0)
        sizes[label]=b
results={}
for label,data in sizes.items():
    folder=a.out/label;folder.mkdir()
    inp=folder/'input';inp.write_bytes(data);inp.chmod(0o755)
    dest=folder/'output';sentinel=b'unchanged-destination';dest.write_bytes(sentinel)
    rec={'original':digest(data),'source':run([a.lean,'--run',a.witness,inp,text]),'nativeGates':run([a.lean,'--run',a.gates,inp,text]),'originalExec':run([inp,'--version']),'command':run([a.cli,'--set-rpath',text,'--output',dest,inp])}
    assert rec['nativeGates'][0]==0 and rec['originalExec'][0]==0, (label,rec)
    if rec['command'][0]==0:
        dest.chmod(0o755);rec['outputExec']=run([dest,'--version'])
    else: assert dest.read_bytes()==sentinel
    assert inp.read_bytes()==data
    rec['destination']=digest(dest.read_bytes())
    results[label]=rec
    print(label,rec['source'][0],rec['command'][0],rec['nativeGates'][1],flush=True)
(a.out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
