import SparseFile
import SourceRoleView
open Patchelf Elf ClassView I386Image StoredNeeded MappedPathSet PoolSource SingleSource
open FixedOrigin.GrowingNames (core eligible actual_core)
namespace SourceReads

def excluded (b : File) (f : Format) :=
  !(f.wide && !f.msb) || b.size < f.header.size ||
      b.field f f.header 0 .machine != 183 || b.field f f.header 0 .kind != 3

theorem excluded_actual (x f) : excluded (actual x) f = eligible f x := rfl
theorem parsedImage (q : Project src raw force) : view (image q.p src) = .ok (q.p.model src q.s.view.format).v := by
  have h := (q.p.model src q.s.view.format).parsed q.frame
  rw [model_out] at h; exact h

def fresh (q : Project src raw force) : Except String {t : PathNameSource //
    pathNameSource (image q.p src) = .ok (some t) ∧ t.view = (q.p.model src q.s.view.format).v} := do
  let m := q.p.model src q.s.view.format
  let b := sparse q
  let f := q.s.view.format
  let ⟨f',hid⟩ ← getRead (identify (b.window ⟨0,16⟩))
  let ⟨same⟩ ← demand (f'=f) "projected format"
  have id := hid.trans (congrArg Except.ok same)
  let ⟨ok⟩ ← demand (excluded b f = false) "projected ELF header"
  let ⟨some t,reads⟩ ← getRead (core m.v f b.size (adapter b m.v f)) | throw "no fresh name source"
  let eq : pathNameSource (image q.p src) = .ok (some t) := by
    dsimp only [b] at id ok reads
    rw [sparse_eq] at id ok reads
    rw [adapter_actual] at reads
    apply Eq.trans (actual_core (b:=image q.p src) (v:=m.v) (f:=f) id ?_ ?_) reads
    · exact (excluded_actual ..) ▸ ok
    · exact parsedImage q
  return ⟨t,eq,by
    have hv := SingleSource.electedView eq
    exact Except.ok.inj (hv.symm.trans (parsedImage q))⟩
end SourceReads
