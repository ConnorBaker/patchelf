"""Independently relate the literal old callback and check all other ordinary source bytes."""
from pathlib import Path
def compare(old,new):
    anchor='  let input ← IO.FS.readBinFile path\n'
    start=old.index(anchor,old.index('def flagFile ('))+len(anchor)
    original=old[start:old.index('def flagHelp :=',start)]
    lo=original.index('  let publish (ready :');hi=original.index('  let mut rejected',lo)
    block=original[lo:hi]
    changed=original[:lo]+original[hi:]
    assert changed.count('publish bytes')==4
    ordinary=new[new.index('def ordinaryFlagInput '):new.index('/-- Choose an action before executing it.')]
    assert ordinary[ordinary.index(' := do\n')+len(' := do\n'):]==changed.replace('publish bytes','commitPrepared a opts path input bytes')
    return block
def make(path,old,new):
    block=compare(old,new)
    path.write_text('import Patchelf.CLI.Flags\nnamespace Patchelf.CLI\nopen Patchelf.Elf\n'+
      'abbrev PriorAlternative := ByteArray → ByteArray → Except String (Option ByteArray)\n'+
      block.replace('  let publish (ready :','def priorPublication (a : FlagArgs) (opts : Options) (path : System.FilePath) (input : ByteArray)\n    (alternative : Option PriorAlternative) (ready :',1)+
      'theorem originalWithoutRegistration (a opts path input ready) :\n'+
      '    priorPublication a opts path input none ready = commitPrepared a opts path input ready := rfl\nend Patchelf.CLI\n')
