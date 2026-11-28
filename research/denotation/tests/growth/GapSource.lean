import ElfTheory.FirstPathPublication

open ElfTheory Editor.Header

private def qualified (src name : ByteArray) : Option { _size : Nat × Nat // ∃ p : FirstPath.Plan src name,
    FirstPath.set? src name false = some p.output ∧ p.permitted ∧ p.Published } := do
  let ⟨(o,pool),original⟩ ← (FirstPath.original? src name).attach
  let ⟨idx,inside⟩ ← (List.range o.root.programs.size).attach.find? fun i => o.root.programs[i.val]?.any (·.kind == 1)
  let width := pool.file.len+name.size+1
  let ⟨pos,start⟩ ← (FirstPath.position? o pool width idx [] true).attach
  let ⟨site,geom⟩ ← (ExtendedLoad.offer? src o.root.programs idx pos width).attach
  let ⟨p,bound⟩ ← (FirstPath.bind? src name o pool site []).attach
  if paid : p.permitted then
    let cert ← p.certificate?.attach
    if prior : Addition.setPath? src name false = none then
      return ⟨(pos,p.output.size), FirstPath.set_from_original original (List.mem_range.mp inside)
        start geom bound paid (Option.isSome_iff_exists.mpr ⟨_,cert.property⟩) prior⟩
    else none
  else none

def main (args : List String) : IO Unit := do
  let file :: name :: _ := args | throw <| IO.userError "file and name"
  let src ← IO.FS.readBinFile file
  IO.println (repr ((qualified src name.toUTF8).map Subtype.val))
