"""Install a resident first SONAME before changing an existing RUNPATH or provider."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,shutil,json,subprocess as sp
repo,ref,baseline,trial=map(lambda s:Path(s).resolve(),sys.argv[1:])
fixtures=repo/'research/compact-editor/shared-path-inventory/no-clobber/whole-table'
sys.path.insert(0,str(fixtures))
from package import build,section
with TemporaryDirectory(prefix='patchelf-first-resident-later-') as t:
    d=Path(t);old=d/'old';outdir=d/'moved';nested=outdir/'new-provider-directory'
    old.mkdir();outdir.mkdir();nested.mkdir()
    original,_,stopped,_=build(old,competing=True)
    raw=original.read_bytes();sections,dyn=section(raw,6);pool=sections[dyn[6]]
    for root in (outdir,nested):
        for lib in ('libearlier.so','libextra.so'):shutil.copy2(old/lib,root/lib)
    newpath='$ORIGIN/new-provider-directory'
    for label,tool in [('upstream',ref),('selected',baseline),('proposal',trial)]:
        for kind,opts,value in [('existing-path',['--set-rpath',newpath],17),
                                ('existing-provider',['--replace-needed','libearlier.so','libextra.so'],61)]:
            out=outdir/'new.so';out.write_bytes(b'sentinel')
            r=sp.run([tool,'--no-clobber-old-sections','--print-soname','--set-soname','libnewname.so.1','--print-rpath','--print-needed',*opts,'--output',out,original],capture_output=True,text=True)
            print(label,kind,'status',r.returncode,'stdout',repr(r.stdout),'stderr',r.stderr.strip(),flush=True)
            if r.returncode:assert out.read_bytes()==b'sentinel';continue
            b=out.read_bytes(); assert all(raw[s[4]:s[4]+s[5]]==b[s[4]:s[4]+s[5]] for s in [dyn,pool])
            guest=json.loads(sp.check_output([sys.executable,fixtures/'guest.py',out,str(stopped)]))
            assert guest['fixed']==raw[dyn[4]:dyn[4]+stopped].hex() and guest['loaded_by_soname'] and guest['called']==value
            assert sp.check_output([tool,'--print-rpath',out]).strip()==(newpath if kind=='existing-path' else '$ORIGIN').encode()
            print(label,kind,'full extents + compiled old-file getter retained; provider',value,flush=True)
