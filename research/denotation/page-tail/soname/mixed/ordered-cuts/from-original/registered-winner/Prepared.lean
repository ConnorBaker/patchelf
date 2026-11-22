import BareBytes
import CutReadback
import CutValidity
import Context
open Patchelf Elf ClassView MappedPathSet StoredNeeded I386Image PoolSource CLI BareRunpath
namespace OrdinaryImage

structure Published (src raw : ByteArray) (dest file : String) where
  result : Result src raw
  moves : separateOrdinaryPool {outputPath := some ⟨dest⟩} src result.cut.parsed.elf raw false=.ok result.final.clean
  prepared : prepare (args raw dest file) {outputPath := some ⟨dest⟩} src result.cut.parsed.elf result.final.clean=
    .ok (result.final.clean,some result.final.clean)
  selection : movedPublication? (args raw dest file) {outputPath := some ⟨dest⟩} src result.cut.parsed.elf raw=
    some (.ok (result.final.clean,some result.final.clean))

def publishable (src raw : ByteArray) (dest file : String) (c : OriginalField.Cut src raw)
    (typed : c.image.IsValid) : E (Published src raw dest file) := do
  let q ← cleanFrom src raw c typed
  let e := q.cut.parsed.elf
  let s := q.cut.roles
  let o : Options := {outputPath := some ⟨dest⟩}
  let ⟨ok⟩ ← CutValidity.validated c.image typed q.final
  have move := (unforcedDestination (some ⟨dest⟩) src raw e).trans (q.stage.trans ok)
  let ⟨cls⟩ ← demand (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183) "not the native file publisher"
  let ⟨single⟩ ← demand (PathOccurrences.multiple s=false) "multiple original paths"
  let ⟨plain⟩ ← demand (raw.data.contains 0=false) "counted path"
  let ⟨enrolled⟩ ← demand (s.worlds.any (fun world => world.2.any fun x => x.strings.any
    (fun kv => pathTag kv.1 && kv.2.isNone))=false) "unreadable original path"
  have old : pathNameSource src=.ok (some s) := q.cut.original
  have elected : PathOccurrences.evidence src raw false=.ok (.registered (some s)) := by
    simp only [PathOccurrences.evidence,old,Option.any_some,enrolled,Bool.false_and,Bool.false_eq_true,if_false];rfl
  let ⟨os⟩ ← ImagePublic.payloads q.final
  let ⟨larger⟩ ← demand (q.final.file.size≠src.size) "identity or equal-size candidate"
  have changed : q.final.clean≠src := by
    rw [q.final.fileActual] at larger
    intro h;apply larger;rw [h];rfl
  have pair := PackageRpath.Publication.dataPair raw src q.final.clean s dest #[file] o cls.1 cls.2.1 cls.2.2
    plain single old elected changed q.retained.mapped os
  have data := (BareRunpath.data_eq raw src q.final.clean dest file o).trans pair
  let ⟨empty⟩ ← demand ((pathProgramReads src e).isEmpty=true ∧ e.phdrs.any (·.type==Layout.PhType.PT_NOTE)=false)
    "original program views require independent retention"
  have prep : prepare (args raw dest file) o src e q.final.clean=.ok (q.final.clean,some q.final.clean) := by
    simp [BareRunpath.prepare,data,empty.1,empty.2,checkMappedNotes,bind,Except.bind,pure,Except.pure]
  return ⟨q,move,prep,by rw [BareRunpath.unforced (by rfl),move];exact congrArg some prep⟩

def classify (src raw : ByteArray) (dest file : String) : E (Published src raw dest file) := do
  let ⟨c,typed⟩ ← OriginalField.withCut src raw (P:=fun e=>PLift e.IsValid) (CutValidity.source src raw)
  publishable src raw dest file c typed.down

end OrdinaryImage
