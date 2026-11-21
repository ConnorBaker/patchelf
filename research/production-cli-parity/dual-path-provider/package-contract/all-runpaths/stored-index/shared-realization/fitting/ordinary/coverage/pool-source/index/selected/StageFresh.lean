import StageWindow
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image SourceReads
open FixedOrigin.GrowingNames (core eligible actual_core)
namespace Staged

def excluded (b : File) (f : Format) :=
  !(f.wide && !f.msb) || b.size < f.header.size ||
      b.field f f.header 0 .machine != 183 || b.field f f.header 0 .kind != 3

def readNames (b : File) (v : View) (f : Format) {out : ByteArray}
    (wire : b=SourceReads.actual out) (parsed : view out=.ok v) :
    E {role // pathNameSource out = .ok (some role)} := do
  let ⟨g,hid⟩ ← getRead (identify (b.window ⟨0,16⟩))
  let ⟨same⟩ ← demand (g=f) "projected format"
  let ⟨ok⟩ ← demand (excluded b f=false) "projected machine or class"
  let ⟨some t,reads⟩ ← getRead (core v f b.size (adapter b v f)) | throw "missing name roles"
  return ⟨t,by
    have id := hid.trans (congrArg Except.ok same)
    rw [wire] at id ok reads
    rw [adapter_actual] at reads
    exact (actual_core id (show eligible f out=false from ok) parsed).trans reads⟩

theorem stageView (p : PoolSource.Plan) {src : ByteArray} {f : Format} (g : (p.model src f).Frame) :
    view (image p src)=.ok (p.model src f).v := by
  have h := (p.model src f).parsed g
  rw [show (p.model src f).out=image p src from model_out] at h
  exact h

def firstNames (s : Start src raw force) :
    E {role // pathNameSource (image s.plan src)=.ok (some role)} :=
  let m := s.plan.model src s.source.view.format
  readNames (file src s.plan.words s.plan.area (copied s.plan raw)) m.v m.format
    (file_eq s.first.wire) (stageView s.plan s.frame)
end Staged
