"""Try clearing only the final path tag on inputs refused by the OS-payload guard."""
import argparse, json, hashlib, os, struct, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('old','new','world','out'):
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir()
def cmd(argv):
    q=subprocess.run(argv,capture_output=True,cwd=a.world,env={'PATH':os.defpath,'LC_ALL':'C'},timeout=30)
    return [q.returncode,q.stdout.decode().strip(),q.stderr.decode().strip()]
newrep=json.loads((a.new/'normal/report.json').read_text());oldrep=json.loads((a.old/'normal/report.json').read_text())
result={}
def osread(b):
    off=struct.unpack_from('<Q',b,32)[0]
    rs=[struct.unpack_from('<IIQQQQQQ',b,off+56*i) for i in range(struct.unpack_from('<H',b,56)[0])]
    return [(r[0],b[r[2]:r[2]+r[5]].hex()) for r in rs if 0x60000000<=r[0]<=0x6fffffff and r[0] not in (0x6474e551,0x6474e552)]
for k,r in newrep.items():
    if oldrep[k]['command'][0] or not r['command'][0]:continue
    case=k.removeprefix('normalB-').removesuffix('-remove')
    src=a.world/case/'source';b=bytearray(src.read_bytes())
    ph=struct.unpack_from('<Q',b,32)[0]
    row=next(p for i in range(struct.unpack_from('<H',b,56)[0]) if (p:=struct.unpack_from('<IIQQQQQQ',b,ph+56*i))[0]==2)
    rows=[struct.unpack_from('<QQ',b,pos) for pos in range(row[2],row[2]+row[5],16)]
    n=next((i for i,(tag,idx) in enumerate(rows) if not tag),len(rows))
    paths=[i for i in range(n) if rows[i][0] in (15,29)]
    assert paths==[n-1],(k,paths,n)
    site=row[2]+16*(n-1)
    struct.pack_into('<Q',b,site,0)
    t=a.out/case;t.write_bytes(b);t.chmod(0o755)
    observed=cmd([a.new/'native-ready','--print-rpath',t])
    repeat=a.out/(case+'-repeat');repeat.write_bytes(b'sentinel')
    reissue=cmd([a.new/'native-ready','--remove-rpath','--output',repeat,t])
    oldout=(a.old/'normal'/k).read_bytes()
    result[case]=dict(source=cmd([src,'--version']),witness=cmd([t,'--version']),printed=observed,repeat=reissue,
                     repeatIdentity=(repeat.read_bytes()==b),sameOS=(osread(b)==osread(src.read_bytes())),
                     oldOSSame=osread(oldout)==osread(src.read_bytes()),site=site,old=rows[n-1],sha=hashlib.sha256(b).hexdigest())
print(json.dumps(result,indent=2))
