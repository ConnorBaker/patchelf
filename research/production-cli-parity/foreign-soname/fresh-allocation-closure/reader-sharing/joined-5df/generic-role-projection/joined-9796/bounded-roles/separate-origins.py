"""Keep the runtime DYNAMIC and move only the selected section's physical bytes."""
from pathlib import Path
import argparse,subprocess,hashlib,struct,os,json
p=argparse.ArgumentParser()
for key in ['src','sdk','imports','out']:p.add_argument('--'+key,required=True,type=lambda x:Path(x).resolve())
a=p.parse_args();a.out.mkdir()
src=a.src.read_bytes()
assert hashlib.sha256(src).hexdigest()=='bbd9810afe097ad078df2ed66a43247e8ed5d15193f1ec92e555e08f3d4d520a'
sht=struct.unpack_from('<Q',src,40)[0];section=sht+21*64
origin,n=struct.unpack_from('<QQ',src,section+24);assert n==528
copy_at=len(src);results={}
for changed in [False,True]:
 data=bytearray(src+src[origin:origin+n]);struct.pack_into('<Q',data,section+24,copy_at)
 if changed:
    off,=(p for p in range(copy_at,copy_at+n,16) if struct.unpack_from('<Q',data,p)[0]==29)
    struct.pack_into('<Q',data,off+8,0)
 f=a.out/('different' if changed else 'same');f.write_bytes(data)
 q=subprocess.run([a.sdk/'bin/lean','--run',Path(__file__).with_name('SeparateOrigins.lean'),f],env=os.environ|{'LEAN_PATH':str(a.imports)},capture_output=True,text=True,check=True)
 line=q.stdout.strip();val=str(not changed).lower()
 assert f'rowsEqual={val} refsEqual={val} counts=7,7 gate=expected one linked DYNAMIC' in line,line
 results[f.name]=dict(sha=hashlib.sha256(data).hexdigest(),output=line)
(a.out/'report.json').write_text(json.dumps(results,indent=2)+'\n')
