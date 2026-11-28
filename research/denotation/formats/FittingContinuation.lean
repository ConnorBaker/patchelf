import HeaderRoles
import ElfTheory.FirstPathPublication
import Std.Do
open Editor Editor.Header ElfTheory

/-- A changed fitting SET uses an exact source-selected write. Any acquired reader
    whose actual source spans survive that write also survives the composed edit. -/
theorem fitting_preserves {head : ByteArray → Option ByteArray} (first : head src = some mid)
    (slot : PathFitting.Slot mid name) (change : Addition.changesPath? mid name force = some true)
    (room : Addition.FittingSource force slot) (q : Acquisition.Query α)
    (bound : ∀ a ∈ q.spans mid, a.stop ≤ mid.size) (held : preserves mid (q.spans mid) slot.writes) :
    ∃ out, (head src >>= fun b => FirstPath.set? b name force) = some out ∧
      q.run out = q.run mid ∧ Addition.PathReads mid out name force := by
  obtain ⟨set,⟨out,hit,reads⟩,_⟩ := Addition.path_fitting_from_source change room
  obtain rfl := Option.some.inj (set.symm.trans hit)
  exact ⟨_,Option.bind_eq_some_iff.mpr ⟨_,first,FirstPath.prior set⟩,
    q.locality _ _ (fun a ha => OldStorage.emit_keeps _ _ _ _ held ha (bound a ha)),reads⟩

open Std.Do in
private theorem strict (x : Option α) (P : α → Prop) :
    (⊢ₛ (wp x).apply (PostCond.noThrow fun a => ⌜P a⌝)) ↔ ∃ a, x = some a ∧ P a := by
  cases x <;> simp [wp, Option.instWP._aux_1, Id.run, OptionT.run, PostCond.noThrow]

open Std.Do in
example (h : Option α) (k : α → Option β) (P : β → Prop) :
    (⊢ₛ (wp (h >>= k)).apply (PostCond.noThrow fun b => ⌜P b⌝)) ↔
      ∃ b, (∃ a, h = some a ∧ k a = some b) ∧ P b := by
  rw [strict]
  change (∃ b, h.bind k = some b ∧ P b) ↔ _
  simp only [Option.bind_eq_some_iff]

/-- Source-side EOF offer at this package's LOAD, with the elected virtual wire
    enrolled. This runs before either the ordinary winner or its final reader. -/
private def supplied (src name : ByteArray) (wire : Area) : Option (FirstPath.Plan src name) := do
  let (o,pool) ← FirstPath.original? src name
  guard (Addition.setPath? src name false).isNone
  let size := pool.file.len+name.size+1
  (List.range o.root.programs.size).findSome? fun i => do
    let pos ← ExtendedLoad.start? src o.root.programs i pool.alignment size
    let loc ← ExtendedLoad.offer? src o.root.programs i pos size
    let p ← FirstPath.bind? src name o pool loc [wire]
    guard (p.permitted && p.certificate?.isSome)
    return p

/-- STACK retains the name glibc took from the original PT_INTERP. The growth
    may supply a different mapped address for those same bytes. -/
private def keepRegistered (src path : ByteArray) : Option ByteArray := do
  let before ← HeaderRoles.prepare src none (some true)
  let (_, name, _) ← before.pointer
  let mid ← FirstPath.set? src path
  let after ← HeaderRoles.prepare mid none (some true)
  let (p, _, pos) ← after.pointer
  let granted := {after with pointer := some (p, name, pos)}
  return emit mid (← granted.choose mid)

def main (args : List String) : IO Unit := do
  if let ["keep-registered",src,path,dst] := args then
    let some out := keepRegistered (← IO.FS.readBinFile src) (← IO.FS.readBinFile path)
      | throw <| IO.userError "no retained registration"
    return ← IO.FS.writeBinFile dst out
  let [srcfile,namefile,pathfile,outfile] := args | throw <| IO.userError "source name path alternate"
  let src ← IO.FS.readBinFile srcfile
  let name ← IO.FS.readBinFile namefile
  let path ← IO.FS.readBinFile pathfile
  let some t := HeaderRoles.prepare src (some name) (some true) | throw <| IO.userError "header grant"
  let some (p,_,_) := t.pointer | throw <| IO.userError "missing interpreter"
  let some l := t.ps.find? (fun l => l.kind == 1 && l.info &&& 4 != 0 && l.file.covers p.file) | throw <| IO.userError "nominal source origin"
  let va := l.va+p.file.pos-l.file.pos
  let some ws := t.offer src p.file.pos va | throw <| IO.userError "nominal offer"
  let alt := emit src ws
  let some actual := HeaderRoles.edit src (some name) (some true) | throw <| IO.userError "ordinary header refusal"
  unless (FirstPath.choose? actual path [⟨p.va,name.size+1⟩]).isNone do throw <| IO.userError "changed old root admitted"
  let some chosen := supplied alt path ⟨va,name.size+1⟩ | throw <| IO.userError "no source-certified supply"
  unless (FirstPath.choose? alt path [⟨va,name.size+1⟩]).map FirstPath.Plan.output == some chosen.output do
    throw <| IO.userError "framed election differs from source-certified offer"
  unless FirstPath.set? alt path == some chosen.output do throw <| IO.userError "ordinary setter chose different file"
  IO.FS.writeBinFile outfile alt
