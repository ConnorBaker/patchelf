import CompleteObjects
import DeclaredRoster
open Patchelf Elf ClassView MappedPathSet PoolSource
namespace SingleSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

abbrev Elected (q : Project src raw force) := { t : PathNameSource //
  pathNameSource (image q.p src) = .ok (some t) ∧ t.view = (q.p.model src q.s.view.format).v }

private theorem remaining (a : initialObjects src = .ok v) (b : initialObjects out = .ok v)
    (kept : retainObjectValues src out v v = .ok ()) :
    retainChanged src out = (if out == src then pure () else retainRuntimeRelocations src out) := by
  unfold retainChanged
  split
  · rfl
  · cases h : retainRuntimeRelocations src out with
    | error => rfl
    | ok done => cases done; simp only [bind,Except.bind,a,b,kept]

def fromElected (src raw : ByteArray) (force : Bool)
    (elect : (q : Project src raw force) → Except String (Elected q)) :
    Except String {q : Project src raw force //
      Single.moveRawPool src q.s raw force = .ok (image q.p src) ∧
      retainChanged src (image q.p src) = (if image q.p src == src then pure ()
        else retainRuntimeRelocations src (image q.p src)) ∧
      ∃ v, initialObjects src = .ok v ∧ initialObjects (image q.p src) = .ok v ∧
        retainObjectValues src (image q.p src) v v = .ok ()} := do
  let q ← acquire src raw force
  let ⟨made⟩ ← q.complete
  let ⟨t,seen,geometry⟩ ← elect q
  let ⟨cert⟩ ← q.declaredRosters
  let ⟨locations,markers⟩ := cert t seen
  let ⟨all⟩ ← q.completeObjects t seen geometry locations markers
  return ⟨q,made,by
    obtain ⟨v,before,after⟩ := all
    have kept : retainObjectValues src (image q.p src) v v = .ok () := by simp [retainObjectValues]; rfl
    exact ⟨remaining before after kept,v,before,after,kept⟩⟩
end SingleSource
