"""Check all former successful qualifiers against the shared 33-root release from authenticated historical sources."""
from pathlib import Path
import os,shutil,subprocess as sp,sys
from tempfile import TemporaryDirectory
here=Path(__file__).resolve().parent
release=Path(sys.argv[1]).resolve()
repo=here.parents[5]
revision='1707d35e2c99a62d6bb8ca019fb0d80d106abc74'
def old(name):
    return sp.check_output(['git','-C',repo,'show',revision+':editor/proofs/'+name+'.lean'],text=True)
with TemporaryDirectory(prefix='patchelf-nix-prior-') as work:
    a=Path(work)
    for mod in ('Complete','GeneralNumeric','Retirement'): (a/(mod+'.lean')).write_text(old(mod))
    n=old('Named').replace('import Public','import Named',1)
    (a/'NamedBefore.lean').write_text(n[:n.index('theorem both')]+'end Fit.Named\n')
    s=old('Slot').replace('import Named','import Slot\nimport NamedBefore',1).replace('deriving instance DecidableEq for Area, Entry\n','')
    (a/'SlotBefore.lean').write_text(s.replace('namespace Fit\n','namespace Fit.Before\n',1).replace('end Fit\n','end Fit.Before\n'))
    nix=old('NixFixup')
    body=nix[nix.index('  let construct (rev'):nix.index('\nend NixFixup')]
    assert body.replace('← Fit.qualifiedAction rev src target','← setter rev src target') in (here/'NixAdmission.lean').read_text()
    sp.run([sys.executable,here.parent/'independent-retirement/bind.py',a/'LiteralNix.lean'],check=True)
    for file in here.glob('*.lean'): shutil.copyfile(file,a/file.name)
    sp.run([sys.executable,here/'enrich.py',a],check=True)
    env=dict(os.environ,LEAN_PATH=':'.join(map(str,[a,release/'proofs/.lake/build/lib/lean',release/'.lake/build/lib/lean',
      release/'proofs/.lake/packages/batteries/.lake/build/lib/lean'])))
    for mod in ('Complete','GeneralNumeric','Retirement','SourceSelect','NamedBefore','NamesBridge','SlotBefore','FinishBridge',
                'FittingBridge','Accept','Enriched','Admission','NixAdmission','LiteralNix','PublicPrior'):
        sp.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=2200000','-o',mod+'.olean',mod+'.lean'],cwd=a,env=env,check=True)
    sp.run(['leanchecker','--fresh','PublicPrior'],cwd=a,env=env,check=True)
