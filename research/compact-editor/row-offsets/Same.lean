import Editor.Header
namespace Editor.Header
structure RowLayout where
  kind : Nat
  offset : Nat
  va : Nat
  size : Nat
  extent : Nat
  info : Nat
  alignment : Nat

def Format.layout (f : Format) (program : Bool) : RowLayout :=
  if program then
    if f.wide then ⟨0,8,16,32,40,4,48⟩ else ⟨0,4,8,16,20,24,28⟩
  else
    if f.wide then ⟨4,24,16,32,32,40,48⟩ else ⟨4,16,12,20,20,24,32⟩

def Format.oldFlags (f : Format) := (f.layout true).info
def previousEntry (f : Format) (fileSize : Nat) (program : Bool) (base : Nat)
    (field : Nat → Nat → (Entry → Nat) → Except String Nat) : Except String Entry := do
  let row := f.layout program
  let kind ← field row.kind 4 (·.kind)
  let pos ← field row.offset f.width (·.file.pos)
  let size ← field row.size f.width (·.file.len)
  let va ← field row.va f.width (·.va)
  let extent ← if program then field row.extent f.width (·.extent) else pure size
  let info ← field row.info 4 (·.info)
  let align ← field row.alignment f.width (·.alignment)
  unless (!program && kind == 8) || pos+size ≤ fileSize do throw "ELF extent exceeds file"
  let name ← if program then pure 0 else field 0 4 (·.nameIndex)
  return ⟨base,kind,⟨pos,size⟩,va,extent,info,align,name⟩

theorem sameEntry (f : Format) (fileSize : Nat) (program : Bool) (base : Nat)
    (field : Nat → Nat → (Entry → Nat) → Except String Nat) :
    previousEntry f fileSize program base field = entryOf f fileSize program base field := by
  rcases f with ⟨wide,big⟩
  cases wide <;> cases program <;> rfl
def previousWrites (f : Format) (p q : Entry) (pos va pa : Nat) (raw : ByteArray) (extension : Writes) : Writes :=
  let sh := f.layout false
  let ph := f.layout true
  let sec := f.putWord q.base
  let seg := f.putWord p.base
  let fields := [sec sh.va va, sec sh.offset pos, sec sh.size raw.size,
    seg ph.offset pos, seg ph.va va, seg f.physical pa,
    seg ph.size raw.size, seg ph.extent raw.size] ++ extension
  fields
def selectedWrites (f : Format) (p q : Entry) (pos va pa : Nat) (raw : ByteArray) (extension : Writes) : Writes :=
  let sec := f.putWord q.base
  let seg := f.putWord p.base
  let fields := [sec (f.rowAddress false) va, sec (f.rowOffset false) pos, sec (f.rowSize false) raw.size,
    seg (f.rowOffset true) pos, seg (f.rowAddress true) va, seg f.physical pa,
    seg (f.rowSize true) raw.size, seg f.memorySize raw.size] ++ extension
  fields
theorem sameWrites (f : Format) (p q : Entry) (pos va pa : Nat) (raw : ByteArray) (extension : Writes) :
    previousWrites f p q pos va pa raw extension = selectedWrites f p q pos va pa raw extension := by
  rcases f with ⟨wide,big⟩
  cases wide <;> rfl
theorem sameTailAndStack (f : Format) (load : Entry) (size : Nat) :
    [f.putWord load.base (f.layout true).size size, f.putWord load.base (f.layout true).extent size] = [f.putWord load.base (f.rowSize true) size, f.putWord load.base f.memorySize size] ∧ f.oldFlags = f.programFlags ∧ (f.layout true).alignment = (f.rowAlignment true) := by
  rcases f with ⟨wide,big⟩
  cases wide <;> exact ⟨rfl,rfl,rfl⟩
end Editor.Header
