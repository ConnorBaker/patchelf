import argparse,hashlib,os,struct,subprocess,json
from pathlib import Path
parser=argparse.ArgumentParser()
for key in ['source','out','lean','old-runner','new-runner','old-imports','new-imports']:
    parser.add_argument('--'+key,required=True)
args=parser.parse_args()
d=Path(args.out).resolve()
d.mkdir(parents=True,exist_ok=False)
source=Path(args.source)
raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='542314488f43901342c49281f2381297cf829ed63296c0653f24141811100423'
sh=struct.unpack_from('<Q',raw,40)[0]
szh,count=struct.unpack_from('<HH',raw,58)
di=next(i for i in range(count) if struct.unpack_from('<I',raw,sh+i*szh+4)[0]==6)
cases={}
for name,n in [('wrong-link-short',16),('wrong-link-same',struct.unpack_from('<Q',raw,sh+di*szh+32)[0])]:
    data=bytearray(raw)
    h=bytearray(raw[sh+di*szh:sh+(di+1)*szh]);struct.pack_into('<Q',h,32,n);struct.pack_into('<I',h,40,26)
    data[sh+2*szh:sh+3*szh]=h
    f=d/name;f.write_bytes(data);cases[name]=f
lean=Path(args.lean).resolve()
report={}
for name,f in cases.items():
    report[name]={'sha256':hashlib.sha256(f.read_bytes()).hexdigest()}
    for label,driver,path in [('old',args.old_runner,args.old_imports),('B',args.new_runner,args.new_imports)]:
        drv=Path(driver).resolve(); r=subprocess.run([lean,'--run',drv,f,'libc.so.6'],cwd=drv.parent,env=os.environ|{'LEAN_PATH':path},capture_output=True,text=True)
        report[name][label]=[r.returncode,r.stdout,r.stderr]
(d/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
for name,wanted in [('wrong-link-short',0),('wrong-link-same',1)]:
    old,new=(report[name][cut] for cut in ('old','B'))
    assert old == new and old[0] == wanted
    assert ('stored index 1508' in old[1]) if wanted == 0 else ('expected one linked DYNAMIC' in old[2])
