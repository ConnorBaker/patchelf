import Schedule
open Patchelf.Elf Patchelf.Elf.ClassView
namespace SourceWindow

private instance (sites : Array PathIndex) (text : ByteArray) (s : PathIndex) (i : Nat) :
    Decidable (PathIndex.Candidate sites text s i) := by unfold PathIndex.Candidate; infer_instance

/-- This test family has a common requested index in the original SONAME.
    Other eligible stored plans can use different spellings per elected role. -/
def common (p : MappedPathSet.Plan) (src text : ByteArray) (i : Nat) :
    Except String (PLift (PathIndex.Resources p.format src text p.sites (fun _ => true)
      (p.sites.toList.map (fun s => (s,i))) p.fixed p.reads)) := do
  let slots := p.sites.toList
  if h : ∀ s ∈ slots, PathIndex.Candidate p.sites text s i then
    let picked := slots.map (fun s => (s,i))
    if licensed : StoredNeeded.Licensed src (PathIndex.words p.format picked ++ p.fixed) p.reads then
      return ⟨⟨⟨by simp [Function.comp_def], by
        intro s j member
        obtain ⟨x,hx,eq⟩ := List.mem_map.mp member
        cases eq
        exact ⟨h s hx,fun _ => rfl⟩⟩,licensed⟩⟩
  throw "original SONAME index is not licensed across all path roles"

end SourceWindow

def main (args : List String) : IO Unit := do
  let [path,dest,text] := args | throw (IO.userError "source template request")
  let b ← IO.FS.readBinFile path
  let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "missing source")
  let some row := (s.linked[0]?.bind (fun r => r.rows.find? (·.1 == 14))) | throw (IO.userError "SONAME")
  let t := text.toUTF8
  let p ← IO.ofExcept (MappedPathSet.prepare b s 29 true t.isEmpty)
  let _ ← IO.ofExcept (SourceWindow.common p b t row.2)
  let out := StoredNeeded.emit b (PathIndex.words p.format (p.sites.toList.map (fun site => (site,row.2))) ++ p.fixed)
  let computed ← IO.ofExcept (MappedPathSet.stored b s 29 t)
  if computed != out then throw (IO.userError "stored data differed from the original schedule")
  IO.FS.writeBinFile dest out
  IO.println s!"requestedIndex={row.2} pathSites={p.sites.size} fixedAssignments={p.fixed.length} retainedReads={p.reads.length} bytes={out.size}"
#print axioms SourceWindow.common
