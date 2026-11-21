"""Execute installed and moved package trees; withdraw only the requested provider."""
import hashlib,json,os,shutil,subprocess as sp,sys,tempfile
from pathlib import Path
d=Path(sys.argv[1]).resolve();q=d/'guestkit/usr/bin/qemu-i386-static'
loader=d/'guestkit/cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2'
res={}
with tempfile.TemporaryDirectory() as td:
    t=Path(td);(t/'guest/lib').mkdir(parents=True);shutil.copy(loader,t/'guest/lib/ld-linux.so.2')
    for label in ['both-b','busy','allbusy']:
        original=d/'inputs'/label;install=t/(label+'-initial');moved=t/(label+'-relocated')
        for bindir in ['a','b']:(install/bindir).mkdir(parents=True)
        shutil.copy(d/'inputs/old.so',install/'b/libchoice.so');shutil.copy(d/'inputs/both.so',install/'a/VER_2')
        shutil.copy(original,install/'original');(install/'original').chmod(0o755)
        result=sp.run([d/'native','--set-rpath','$ORIGIN/a','--replace-needed','libchoice.so','VER_2','--output',install/'edited',install/'original'],check=True,capture_output=True)
        for location in ['initial','relocated','withdrawn']:
            if location=='relocated':install.rename(moved)
            path=install if location=='initial' else moved
            if location=='withdrawn':(path/'a/VER_2').unlink()
            for name in ['original','edited']:
                for eager in [False,True]:
                    proc=sp.run([q,'-L',t/'guest',*(['-E','LD_BIND_NOW=1']if eager else []),path/name],capture_output=True,env={'PATH':os.environ['PATH'],'LC_ALL':'C'})
                    key='/'.join([label,location,name,'eager'if eager else 'lazy'])
                    res[key]=dict(status=proc.returncode,stderr=proc.stderr.decode('utf8','replace').replace(str(t),'<temporary>'),file=hashlib.sha256((path/name).read_bytes()).hexdigest())
                    if name=='edited':assert proc.returncode==(127 if location=='withdrawn' else 88),(key,proc.stderr)
(d/'relocated.json').write_text(json.dumps(res,sort_keys=True,indent=2)+'\n')
