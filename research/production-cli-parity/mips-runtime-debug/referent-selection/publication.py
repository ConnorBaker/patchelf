"""Check publication sentinels on native MIPS dependency and path commands."""
import hashlib,json,struct,subprocess,sys
from pathlib import Path
aliases,trailing,prior,new,out=map(lambda s:Path(s).resolve(),sys.argv[1:])
out.mkdir()
sentinel=b'untouched preexisting output\n'
report={}
def check(key,source,flags,editor):
    dest=out/'published';dest.write_bytes(sentinel);before=source.read_bytes()
    run=subprocess.run([editor,*flags,'--output',dest,source],capture_output=True,text=True)
    assert source.read_bytes()==before
    data=dest.read_bytes()
    report[key]=[run.returncode,run.stdout,run.stderr,'sentinel' if data==sentinel else 'source' if data==before else hashlib.sha256(data).hexdigest()]
for mode in ['single','same','different']:
    for kind,src,flags in [
        ('add-path',aliases/(mode+'-source'),['--force-rpath','--set-rpath','$ORIGIN/lib']),
        ('drop-needed',aliases/(mode+'-source'),['--remove-needed','libfoo.so']),
        ('remove-path',trailing/(mode+'-source'),['--remove-rpath'])]:
        check(mode+'-'+kind,src,flags,new)
divergent=out/'source-divergent'
b=bytearray((trailing/'same-source').read_bytes())
for i in range(33):
    tag,value=struct.unpack_from('<II',b,0x20000+i*8)
    if tag==29:
        struct.pack_into('<I',b,0x20000+i*8,0)
        break
else:raise ValueError('fixture lacks active nominal RUNPATH')
divergent.write_bytes(b)
for key,editor in [('prior',prior),('review',new)]:
    check(key+'-absent-request',divergent,['--remove-needed','no-such.so'],editor)
(out/'publication.json').write_text(json.dumps(report,indent=2)+'\n')
oracle=Path(__file__).with_name('publication-b286.json')
if oracle.exists() and hashlib.sha256(new.read_bytes()).hexdigest()=='f18f1dcc21622b23ecd19c7d290c3ee93b7c2f2abad17d82b786c51759dc1caf':
    assert report==json.loads(oracle.read_text())
