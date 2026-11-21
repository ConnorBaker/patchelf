"""Run the two normal FORCE commands on the existing 42 installed originals."""
import argparse
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess as sp
import sys
import tempfile
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
corpus=here.parents[3]/'ordinary-comparison/corpus'
sys.path.insert(0,str(corpus/'new-spelling'))
from check import roles, digest, inspect, upstream_sha, selected_sha, wanted

def guest(lib, alternate, root):
    code="""import ctypes as c, pathlib,sys
try:
 lib=c.CDLL(sys.argv[1]);lib.TLS_method.restype=c.c_void_p;print('TLS_method',bool(lib.TLS_method()))
 for f in sorted({s.split()[-1] for s in pathlib.Path('/proc/self/maps').read_text().splitlines() if '/libcrypto.so.3' in s}):print(f)
except OSError as e:print(str(e));sys.exit(1)
"""
    env={'LC_ALL':'C','LD_LIBRARY_PATH':str(alternate)}
    r=sp.run(['/usr/bin/python3','-I','-S','-c',code,str(lib)],env=env,capture_output=True,text=True)
    return [r.returncode,(r.stdout+r.stderr).replace(str(root),'<root>').strip()]

def main(native,upstream):
    data=json.loads((corpus/'new-spelling/inventory.json').read_bytes())
    manifest=json.loads((corpus/'manifest.json').read_bytes())['files']
    crypto=next(Path(f['path']) for f in manifest if f['path'].endswith('/libcrypto.so.3'))
    assert digest(crypto.read_bytes())==next(f['sha256'] for f in manifest if f['path']==str(crypto))
    result=[]; guests={}
    with tempfile.TemporaryDirectory(prefix='ordinary-force-coverage-') as tmp:
        root=Path(tmp)
        if native.suffix=='.zst':
            with (root/'editor').open('wb') as fh:sp.run(['zstd','-dc',native],stdout=fh,check=True)
            native=root/'editor';native.chmod(0o700)
        assert digest(native.read_bytes())==selected_sha and digest(upstream.read_bytes())==upstream_sha
        package=root/'moved';private=package/'lib';plugins=package/'plugins';competitor=root/'competitor'
        for d in (private,plugins,competitor):d.mkdir(parents=True,exist_ok=True)
        for d in (private,competitor):shutil.copyfile(crypto,d/crypto.name)
        for f in data['files']:
            src=Path(f['path']);before=src.read_bytes();assert digest(before)==f['sha256']
            original=roles(before);paths=[v for v in original[1]['refs'] if v[0] in (15,29)]
            assert len(paths)<=1
            tag,index,text=paths[0] if paths else (None,None,None)
            old=bytes.fromhex(text) if text is not None else None
            family=('absent' if old is None else 'identity' if old==wanted and tag==15 else
                    'stored' if f['common'] else 'fits' if len(old)>=len(wanted) else 'exceeds')
            record=dict(system=f['system'],kind=f['kind'],path=str(src),sha=f['sha256'],old_tag=tag,
                        old_length=len(old) if old is not None else None,
                        old_text=old.decode() if old is not None else None,
                        original_index=index,common=f['common'],family=family,commands={})
            if family=='fits':
                pos=inspect(before)['table_offset'][1]
                while struct.unpack_from('<Q',before,pos)[0] not in (15,29):pos+=16
                image=bytearray(before)
                struct.pack_into('<Q',image,pos,15)
                slot=original[1]['pool'][0]+index
                image[slot:slot+len(old)]=wanted+(b'\0'+b'X'*(len(old)-len(wanted)-1) if len(old)>len(wanted) else b'')
                assert len(image)==len(before)
                record['fitted_image_sha']=digest(image)
            is_ssl=src.name=='libssl.so.3' and f['system']=='conda'
            lib=plugins/'libssl.so.3'
            if is_ssl:
                shutil.copyfile(src,lib);guests['before']=guest(lib,competitor,root)
            for label,tool in [('upstream',upstream),('027b',native)]:
                dst=root/'result';dst.write_bytes(b'sentinel')
                p=sp.run([tool,'--force-rpath','--set-rpath',wanted.decode(),'--output',dst,src],capture_output=True)
                out=dst.read_bytes()
                rec=dict(exit=p.returncode,stderr=p.stderr.decode().strip().replace(str(root),'<root>'))
                if p.returncode:
                    assert out==b'sentinel'
                else:
                    new=roles(out)
                    rec.update(sha=digest(out),size_delta=len(out)-len(before))
                    rpaths=[v for v in new[1]['refs'] if v[0] in (15,29)]
                    rec['path_index']=rpaths[0][1] if len(rpaths)==1 else None
                    rec['old_pool_offset']=original[1]['pool'][0]
                    rec['new_pool_offset']=new[1]['pool'][0]
                    rec['requested']=all([(k,t) for k,_,t in v['refs'] if k in (15,29)]==[(15,wanted.hex())] for v in new)
                    rec['retained']=all([(k,t) for k,_,t in a['refs'] if k not in (15,29)]==
                                        [(k,t) for k,_,t in b['refs'] if k not in (15,29)] for a,b in zip(original,new))
                    if is_ssl:
                        shutil.copyfile(dst,lib);guests[label]=guest(lib,competitor,root)
                        (private/crypto.name).rename(private/'withdrawn')
                        guests[label+'_withdrawn']=guest(lib,competitor,root)
                        (private/'withdrawn').rename(private/crypto.name)
                record['commands'][label]=rec
            result.append(record)
            assert digest(src.read_bytes())==f['sha256']
    return dict(request=wanted.decode(),native=selected_sha,upstream=upstream_sha,ssl=guests,files=result)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('selected',type=Path);p.add_argument('upstream',type=Path)
    args=p.parse_args()
    print(json.dumps(main(args.selected.resolve(),args.upstream.resolve()),indent=1))
