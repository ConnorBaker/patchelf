import ElfTheory.FirstPath

open ElfTheory Editor Header

def main (args : List String) : IO Unit := do
  let [file, output] := args | throw <| IO.userError "expected original and ordinary output"
  let src ← IO.FS.readBinFile file
  let out ← IO.FS.readBinFile output
  let name := "$ORIGIN/providers".toUTF8
  let some (o,_) := FirstPath.original? src name | throw <| IO.userError "original election failed"
  let [(row,i)] := o.rows.zipIdx.filter (fun (r,_) => r.1 == 10) | throw <| IO.userError "expected one DT_STRSZ"
  let w := o.root.f.width
  let offset := (2*i+1)*w
  let base := o.root.runtime.va + offset
  let pos := o.root.runtime.file.pos + offset
  let subscriber := fun d => [Area.mk (base+d) 1]
  unless row.2 == 74 && src[pos]? != out[pos]? && src[pos+1]? == out[pos+1]? do
    throw <| IO.userError "unexpected size operand"
  for d in [0,1] do
    let some files := LoadMapping.originalFiles? src o.root.programs o.root.pages (subscriber d)
      | throw <| IO.userError "unmapped original subscription"
    unless !files.isEmpty && files.all (· == ⟨pos+d,1⟩) do throw <| IO.userError "wrong file origins"
    let offered := (FirstPath.choose? src name (subscriber d)).map FirstPath.Plan.output
    unless offered == (if d == 0 then none else some out) do throw <| IO.userError "subscriber did not discriminate"
  unless FirstPath.set? src name == some out do throw <| IO.userError "different ordinary publication"
  IO.println s!"DT_STRSZ VA {base}, original file {pos}, original worlds {o.root.pages}: low veto, adjacent byte permits exact public file"
