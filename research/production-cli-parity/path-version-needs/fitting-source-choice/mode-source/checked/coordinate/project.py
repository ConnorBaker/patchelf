"""Materialize the two source-bound comparison diagrams in a fresh directory."""
from pathlib import Path
import subprocess,sys
here=Path(__file__).resolve().parent
out=Path(sys.argv[1])
out.mkdir()
def read(spec):
    return subprocess.check_output(['git','-C',str(here),'show',spec]).decode()
def body(rev,name):
    s=read(rev+':lean/Patchelf/Elf/ClassPlacement.lean')
    return s[s.index('def dynamicValue '):s.index('\ndef need (')].replace('def dynamicValue ',f'def {name} ')
path='research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source/checked/source/FitSelectors.lean'
prior=read('198b29cb:'+path)
lemma=prior[prior.index('private theorem coordinate'):prior.index('\ntheorem dynamic_nonPath')]
(out/'CoordinateComparison.lean').write_text('import Patchelf.Elf.ClassPlacement\nopen Patchelf.Elf.ClassView\nnamespace CoordinateComparison\n\n'+body('2e1ce7d0','before')+body('5df9b2da','after')+lemma.replace('dynamicValue','before')+'\n'+(here/'equivalence.lean.inc').read_text())
