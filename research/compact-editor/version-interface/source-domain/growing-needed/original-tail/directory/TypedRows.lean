import Editor.Header
open Editor Header
namespace TypedRows

def enlarge (e : Entry) (size : Nat) : Entry := {e with file := {e.file with len := size}, extent := size}

def relocate (e : Entry) (pos va size : Nat) : Entry :=
  {e with file := ⟨pos,size⟩, va := va, extent := size}

def loadFields (f : Format) (e : Entry) : Writes :=
  [f.putWord e.base (f.rowSize true) e.file.len, f.putWord e.base f.memorySize e.extent]

def stringFields (f : Format) (e : Entry) : Writes :=
  [f.putWord e.base (f.rowOffset false) e.file.pos, f.putWord e.base (f.rowAddress false) e.va,
   f.putWord e.base (f.rowSize false) e.file.len]

end TypedRows
