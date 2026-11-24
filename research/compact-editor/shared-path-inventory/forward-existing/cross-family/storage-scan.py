"""Observe literal eligibility after restoring just an original detached runpath."""
from pathlib import Path
import json,hashlib,subprocess as sp
import examples as ex
def main(w):
    d=w/'gnu'
    old='$ORIGIN/original-long-provider:/nix/store/'+'1'*31+'a-unused'
    new='$ORIGIN/new:/used-for-a-longer-replacement/'+'a'*160
    src=d/'scan-source.so'
    sp.run([w/'selected-cross','--set-rpath',old,'--output',src,d/'first.so'],check=True)
    before=ex.layout(src); b=src.read_bytes(); off=before['base']+before['index']; raw=old.encode()+b'\0'
    assert b[off:off+len(raw)]==raw
    name='1'*31+'a-unused';scanner=w/'pinned-scanner'
    def read(p):
        return dict(tags=ex.layout(p),binding=ex.probe(p,False),nix=sp.check_output([scanner,p,name]).decode().splitlines(),raw=p.read_bytes()[off:off+len(raw)].hex(),sha=hashlib.sha256(p.read_bytes()).hexdigest())
    rows={'source':read(src),'cases':[],'scanner':hashlib.sha256(scanner.read_bytes()).hexdigest()}
    for mode in ['selected-cross','with-tails','reverse-tails','fresh-only']:
        out=d/'scan-out.so'; shadow=d/'scan-old-extent.so'
        sp.run([w/mode,'--set-rpath',new,'--output',out,src],check=True)
        active=read(out)
        t=active['tags']
        if t['base']<before['base']+before['size'] and before['base']<t['base']+t['size']:
            rows['cases'].append(dict(mode=mode,active=active,overlap=True));continue
        bb=bytearray(out.read_bytes());bb[off:off+len(raw)]=raw;shadow.write_bytes(bb)
        other=read(shadow)
        assert active['tags']==other['tags'] and active['binding']==other['binding']==[29,36]
        assert active['nix']==[] and other['nix']==[name.split('-')[0]]
        rows['cases'].append(dict(mode=mode,active=active,only_original_reinstated=other))
    assert any('only_original_reinstated'in r for r in rows['cases'])
    (w/'storage-scan.json').write_text(json.dumps(rows,indent=2)+'\n')
    print([(r['mode'],'only_original_reinstated'in r,r['active']['nix']) for r in rows['cases']])
if __name__=='__main__':main(Path.cwd())
