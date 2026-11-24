import ForcedGeometry
import VersionFields
import Std.WP

open Editor Header Dynamic Acquisition
open Std.WP
open private Image Image.active Row.tag geometryQuery image from Editor.Dynamic

namespace PathChoice

/-- Control: interpret the existing continuation with source-projected file replies.
    This computes its exact result, but consumes each traversed reply again. -/
def replay (src : ByteArray) (ws : Writes) (q : Query α) :
    Option {x : α // q.run (emit src ws) = x} :=
  match q with
  | .done x => some ⟨x,rfl⟩
  | .bytes a k => do
    if bound : a.stop ≤ src.size then
      let projected := Fit.projected src ws a
      let ⟨result,agrees⟩ ← replay src ws (k projected)
      return ⟨result, by
        rw [Query.run, Fit.window src ws a bound]
        exact agrees⟩
    else none

/-- A single continuation for any downstream consumer of the source-derived geometry. -/
def readings (read : Image → α) (src : ByteArray) (tag pool : Nat) (raw : ByteArray) :
    Option {p : α × α // (image src).map read = .ok p.1 ∧
      (image (emit src (ForcedGeometry.writes src tag 15 pool raw))).map read = .ok p.2} := do
  let g ← ForcedGeometry.certify src tag 15 pool raw
  return ⟨(read g.before,read g.after), by rw [g.original]; rfl, by rw [g.updated]; rfl⟩

def searchCount (v : Image) := ((Image.active v).map Row.tag).countP (fun n => n == 15 || n == 29)
def runCount (v : Image) := ((Image.active v).map Row.tag).count 29

/-- Keep the decoded result, order, multiplicity, address and every original byte reply. -/
def transcript (q : Query α) (src : ByteArray) : α × List (Area × ByteArray) :=
  (q.run src, (q.spans src).map fun a => (a,a.bytes src))

/-- This statement also applies to any extra data held fixed across the two consumers,
    such as the entire original file, its loaned resources and ordered writes. -/
theorem noTransport (left right : Query α) (src out : ByteArray)
    (prior : transcript left src = transcript right src)
    (different : left.run out ≠ right.run out) :
    ¬ ∃ k : (α × List (Area × ByteArray)) → α,
      k (transcript left src) = left.run out ∧ k (transcript right src) = right.run out := by
  rintro ⟨k,hl,hr⟩
  exact different (hl.symm.trans ((congrArg k prior).trans hr))

/-- Both specializations use the very same byte requests and ordinary geometry. -/
def counted (tables : Section.Table × Section.Table) (count : Image → Nat) : Query (Except String Nat) :=
  (geometryQuery tables).run >>= fun geometry => pure (geometry.map count)

/-- Even all ordinary WPs of the original reply agree, for arbitrary normal and exceptional posts. -/
theorem sourceWP (left right : Query (Except String α)) (src : ByteArray)
    (eq : transcript left src = transcript right src) (normal : α → Prop) (error : String → Prop) :
    Std.WP.WP.wp (left.run src) normal error = Std.WP.WP.wp (right.run src) normal error := by
  rw [show left.run src = right.run src from congrArg Prod.fst eq]

end PathChoice
#print axioms PathChoice.readings
#print axioms PathChoice.noTransport
