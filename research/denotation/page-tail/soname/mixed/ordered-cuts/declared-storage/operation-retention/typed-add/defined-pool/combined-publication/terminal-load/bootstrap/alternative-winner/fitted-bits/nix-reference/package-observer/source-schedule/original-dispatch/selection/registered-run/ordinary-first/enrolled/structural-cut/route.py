from pathlib import Path
def route(text):
    start=text.index('def ordinaryFlagInput ')
    end=text.index('/-- Choose an action before executing it.',start)
    original=text[start:end]
    assert original.count('match pathOrNeededBytes a opts input out with\n      | .ok bytes => return ← commitPrepared')==1
    before='''import Commit
namespace Patchelf.CLI
open Patchelf.Elf
abbrev OnReady (opts : Options) (input : ByteArray) :=
  (a : FlagArgs) → (c : ByteArray) → (ready : ByteArray × Option ByteArray) →
  pathOrNeededBytes a opts input c = .ok ready → (IO.Error → IO Unit) → IO Unit
'''
    arg='(approved : OnReady opts input) '
    modified=original.replace('def ordinaryFlagInput ','def ordinaryWith ').replace('(refuse : IO.Error → IO Unit := throw)',arg+'(refuse : IO.Error → IO Unit := throw)')
    for variable in ['out','chosen']:
        marker='match pathOrNeededBytes a opts input '+variable+' with'
        assert modified.count(marker)==1
        lead,tail=modified.split(marker)
        n=tail.index('commitPrepared a opts path input bytes refuse')
        assert n<70
        modified=lead+'match h : pathOrNeededBytes a opts input '+variable+' with'+tail[:n]+tail[n:].replace('commitPrepared a opts path input bytes refuse','approved a '+variable+' bytes h refuse',1)
    return before+modified+'end Patchelf.CLI\n'
if __name__=='__main__':
    import sys
    Path(sys.argv[2]).write_text(route(Path(sys.argv[1]).read_text()))
