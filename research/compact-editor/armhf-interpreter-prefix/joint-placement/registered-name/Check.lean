import Editor.Interpreter

open Editor Editor.Header Editor.Interpreter

private def display (v : Option ByteArray) : String :=
  v.elim "absent" fun p => (String.fromUTF8? p).getD (reprStr p.data)

def paid (src name : ByteArray) : Option (PLift (mappedName src = .ok name)) := do
  let ⟨t,root⟩ ← (rows src true).toOption.attach
  let ⟨p,record⟩ ← (lastInterp t).toOption.attach
  let va := p.va
  let qs := Header.pageSizes.filter (Header.compatible t.2)
  if h : (mappedOffset t p).isOk = false ∧ qs ≠ [] ∧ 0 ∉ name.data ∧
      va+name.size < (Header.format src).limit ∧
      ∀ q ∈ qs, (List.range' va (name.size+1)).mapM (initialByte src t.2 q) = some (name.data.toList ++ [0]) then
    return ⟨mappedName_from_wire (by cases x : rows src true <;> simp_all [Except.toOption])
      (by cases x : lastInterp t <;> simp_all [Except.toOption]) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  else none

def main (args : List String) : IO Unit := do
  let name :: files := args | throw (IO.userError "expected NAME FILE...")
  for file in files do
    let src ← IO.FS.readBinFile file
    let t ← IO.ofExcept (rows src true)
    let pp ← IO.ofExcept (lastInterp t)
    let prefixRow := {pp with file := {pp.file with len := name.toUTF8.size + 1}}
    let qs := pageSizes.filter (compatible t.2)
    let answers := qs.map fun q =>
      let r := cstring (initialByte src t.2 q) ((format src).limit-pp.va) pp.va
      (q,display (r.map (ByteArray.mk ∘ List.toArray)))
    IO.println s!"{file} kernel={display (runtime src).toOption} registered={display (mappedName src).toOption} affine={repr (mappedOffset t pp).toOption} prefixAffine={repr (mappedOffset t prefixRow).toOption} originalProof={(paid src name.toUTF8).isSome} worlds={repr answers}"
