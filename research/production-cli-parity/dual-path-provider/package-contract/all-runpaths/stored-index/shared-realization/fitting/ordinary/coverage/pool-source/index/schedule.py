"""Factor only the byte and row observations of the frozen second prepare."""
from pathlib import Path
import sys

def make(source):
    start = source.index('def role (src : ByteArray)')
    end = source.index('\ndef stored ', start)
    text = source[start:end]
    for old, new, count in [
        ('def role (src : ByteArray)', 'def roleAt (input : Input)', 1),
        ('def prepare (src : ByteArray)', 'def prepareAt (input : Input)', 1),
        ('v.runtimeOrigin (some r.layers) src', 'input.origin v r.layers', 3),
        ('(← rowAt i).bytes src', 'input.window (← rowAt i)', 1),
        ('f.field src f.dynamic (← rowAt (count+1)).pos .tag', 'input.scalar f (f.dynamic.locate .tag (← rowAt (count+1)).pos)', 1),
        ('f.read src cell.pos cell.len', 'input.scalar f cell', 1),
        ('role src v r', 'roleAt input v r', 2),
        (' : Except String Plan :=', ' : Except String MappedPathSet.Plan :=', 1),
    ]:
        if text.count(old) != count:
            raise ValueError(old)
        text = text.replace(old,new)
    return '''import Source
open Patchelf Elf ClassView MappedPathSet StoredNeeded
namespace PoolIndex
structure Input where
  origin : View → List LoadPages → Nat → Nat → Except String Span
  window : Span → ByteArray
  scalar : Format → Span → Nat
def actualInput (bs : ByteArray) : Input :=
  ⟨fun v ls => v.runtimeOrigin (some ls) bs,(·.bytes bs),fun f s => f.read bs s.pos s.len⟩

''' + text + '''
theorem actualPrepare : prepareAt (actualInput bs) source tag pp ra cells syms counted =
    MappedPathSet.prepare bs source tag pp ra cells syms counted := rfl
end PoolIndex
'''
def scalar(source):
    read = source[:source.index('def location (')]
    emitted = source[source.index('theorem emitted_word ('):source.index('private theorem field_read')]
    return (read.replace('import Patchelf.Elf.ClassDynamicReadback',
                         'import Patchelf.Elf.SourceInsertion.Frame\nimport Patchelf.Elf.StoredNeeded')
            + emitted + 'end Patchelf.Research.ShiftedRows\n')

if __name__ == '__main__':
    Path(sys.argv[2]).write_text(make(Path(sys.argv[1]).read_text()))
