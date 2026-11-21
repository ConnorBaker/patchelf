"""Independent ordinary CLI checks on Git-bound and C++-constructed inputs."""
import gzip,hashlib,json,os,shutil,struct,subprocess,sys,tempfile
from pathlib import Path
d=Path(sys.argv[1]).resolve()
prior=Path(sys.argv[2]).resolve()
sys.path.insert(0,str(prior))
from variants import fixtures

inputs=d/'inputs'
h=lambda b:hashlib.sha256(b).hexdigest()
assert h((inputs/'cached').read_bytes())=='e1cba0cb730904a9c39a7bdb79a4fff0b8d008de31a9b19efa5045a7465e5382'
assert h((inputs/'i386').read_bytes())=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
variants=fixtures((inputs/'cached').read_bytes())
i386=(inputs/'i386').read_bytes()
ref=json.load(gzip.open(prior.parent/'native-c326'/'rows.json.gz'))
def target_row(b):
    off=struct.unpack_from('<I',b,32)[0]
    stride,count=struct.unpack_from('<HH',b,46)
    assert stride==40 and count>37
    return list(struct.unpack_from('<10I',b,off+stride*37))
sources={'i386':i386,'cached':(inputs/'cached').read_bytes(),'empty':variants['erased-empty-9'],'link':variants['erased-link']}
cases=[('i386','runpath',['--set-rpath','$ORIGIN/roundtrip proof']),('i386','rpath',['--force-rpath','--set-rpath','$ORIGIN/roundtrip proof']),('cached','identity',['--remove-needed','missing.so']),('empty','empty-REL',['--print-needed','--remove-needed','libfoo.so']),('link','refused-link',['--print-needed','--remove-needed','libfoo.so'])]
e={'candidate':d/'product/lean/.lake/build/bin/patchelf','previous':d/'previous'}
r={}
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp);src=w/'original';out=w/'published'
    for name,label,argv in cases:
        src.write_bytes(sources[name]);src.chmod(0o755)
        r[label]=rec={'source':h(sources[name]),'options':argv}
        for who,editor in e.items():
            out.write_bytes(b'SENTINEL');out.chmod(0o640)
            p=subprocess.run([editor,*argv,'--output',out,src],capture_output=True);data=out.read_bytes()
            x=rec[who]=dict(rc=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode(),sha=h(data),mode=out.stat().st_mode&0o777)
            assert src.read_bytes()==sources[name] and x['mode']==0o640
            if name=='link':
                assert x['rc']==1 and x['stdout']=='libfoo.so\nlibc.so.6\n' and data==b'SENTINEL'
                continue
            assert x['rc']==0
            x['reopened']=subprocess.check_output([editor,('--print-rpath' if name=='i386' else '--print-needed'),out]).decode()
            if name=='i386':assert x['reopened']=='$ORIGIN/roundtrip proof\n'
            if name=='cached':assert data==sources[name]
            if name=='empty':
                assert x['sha']==ref['9/empty/remove']['candidate']['sha'] and x['reopened']=='libc.so.6\n'
                a,b=target_row(sources[name]),target_row(data); assert a[7]==40 and b==a[:7]+[0]+a[8:];x['before']=a;x['after']=b
        assert rec['previous']==rec['candidate'],label
(d/'smoke.json').write_text(json.dumps(r,indent=2,sort_keys=True))
