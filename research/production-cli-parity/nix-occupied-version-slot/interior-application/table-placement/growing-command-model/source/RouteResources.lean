import ExactRestore
import NormalWindow
import OriginalMultiple
open Patchelf Patchelf.CLI Patchelf.Elf Encoder FileTrailer VersionSupport.MovedPool
namespace FixedOrigin.Normal
structure Route {src text : ByteArray} (a : Resources {} src text) where
  multiple : Multiple.Route a.file.resources
  offset : Nat
  collisions : (shared : Bool) → Collision src a.file.parsed.elf
    (planned none src a.file.parsed.elf (a.file.resources.edited false) shared) a.r (a.r.start+offset)
  larger : src.size < encodedFileSize a.table.placed
  valid : ValidLayout a.table.placed

theorem Route.raw {a : Resources {} src text} (q : Route a) : replaceMultiplePathsBytes {} src a.file.parsed.elf text =
    .ok (.bytes (encodeBody a.table.placed)) := by
  obtain ⟨shared,shape⟩ := placed_bytes none src a.file.parsed.elf (a.file.resources.edited false)
  have reject : ¬ ChoiceMeaning src a.file.parsed.elf a.ps (encodeEditWith none a.file.parsed.elf (a.file.resources.edited false) (some src)) := by
    rw [shape]
    exact (q.collisions shared).refutes
  have nonempty : (gaps src a.file.parsed.elf).isEmpty = false := by unfold gaps; rw [a.q.single]; rfl
  have choice := choose_prepared {} src a.file.parsed.elf _ nonempty a.old a.table.useful reject
    (a.q.accepted ((Payload.planned _).trans a.projection) a.headers a.programs)
  exact (Multiple.multiple_exact a.file.resources q.multiple).trans
    (congrArg (fun b => Except.ok (RunResult.bytes b)) (q.multiple.shared.trans choice))

private def fact (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

def route (a : Resources {} src text) (offset : Nat := 1) : Except String (Route a) := do
  let m ← Multiple.capture a.file.resources
  let collisionAt (shared : Bool) := collision src a.file.parsed.elf
    (planned none src a.file.parsed.elf (a.file.resources.edited false) shared)
    a.r (a.r.start+offset) a.q.body a.q.single
  let left ← collisionAt false
  let right ← collisionAt true
  let ⟨size⟩ ← fact (src.size < encodedFileSize a.table.placed) "expected a growing file"
  let ⟨valid⟩ ← fact (ValidLayout a.table.placed) "invalid planned ELF layout"
  return ⟨m,offset,(fun | false => left | true => right),size,valid⟩
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.Route.raw
