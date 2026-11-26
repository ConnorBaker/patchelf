import ElfTheory.Addition

open ElfTheory Editor.Header
/-- Build the original-file witness before publishing either table. -/
def fromFile (src : ByteArray) (requests : List ByteArray) (which := Addition.Selection.needed) : Option (PLift (Addition.Source src requests which)) :=
  [false,true].findSome? fun moved => do
    let ⟨i,binding⟩ ← (Addition.input? src requests moved which).attach
    let ⟨spans,original⟩ ← i.protection?.attach
    let ws := i.stage ++ [(i.bound.root.named.file.pos,i.raw)]
    let ⟨extra,support⟩ ← (i.bound.support? i.after i.raw).attach
    if resources : ((∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans ws) ∧
        Removal.licensed i.bound i.raw extra then
      return ⟨moved,i,spans,extra,binding,original,resources.1,support,resources.2⟩
    else none

def main : List String → IO UInt32
  | ["--set-soname", name, file] => do
    let src ← IO.FS.readBinFile file
    let value := name.toUTF8
    match gate : Addition.changesSoname? src value with
    | some false => have _ := Addition.soname_unchanged gate; return 0
    | some true =>
      let some w := fromFile src [value] .soname | return 1
      have _ := Addition.soname_from_source gate w.down
      return 0
    | none => return 1
  | file :: words => do
    let src ← IO.FS.readBinFile file
    let some witness := fromFile src (words.map String.toUTF8) | return 1
    have _ := Addition.from_source witness.down
    return 0
  | _ => return 2
