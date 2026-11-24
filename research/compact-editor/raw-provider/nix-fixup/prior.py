"""Materialize the original API verbatim ahead of its compatibility proof."""
from pathlib import Path
import subprocess,sys
repo,source=map(Path,sys.argv[1:])
old=subprocess.check_output(['git','-C',repo,'show','7994ad98fd65876f45d3f6593ebc7677bd12273b:editor/proofs/Slot.lean'],text=True)
code=old[old.index('def qualify ('):old.rindex('end Fit')].replace('def qualify (','def originalQualify (',1)
head=old[:old.index('namespace Fit')].replace('import Named','import Slot\nimport Named').replace('deriving instance DecidableEq for Area, Entry\n','')
head+='open private need checked present role idx optionEq pathPair inside qualifyNamed from Slot\nnamespace Fit\n'
source.write_text(head+code+Path(__file__).with_name('PriorTail.inc').read_text())
