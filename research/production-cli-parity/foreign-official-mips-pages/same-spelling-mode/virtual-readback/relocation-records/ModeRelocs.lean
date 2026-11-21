import Track
import ModeCapture
open Patchelf Elf ClassView StoredNeeded
namespace ModeRelocations
open DirectRelocations
private def mark (x : Except String α) : Except String {a // x=.ok a} :=
  match x with
  | .ok y => .ok ⟨y,rfl⟩
  | .error e => .error e
private instance : DecidableEq Span := fun a b =>
  decidable_of_iff (a.pos=b.pos ∧ a.len=b.len) (by cases a; cases b; simp [Span.mk.injEq])
private theorem pages (v : View) (b : ByteArray) (machine : v.format.field b v.format.header 0 .machine=8) :
    v.i386Pages b=none := by
  unfold View.i386Pages View.linuxI386
  simp only [machine,show ((8 : Nat)==3)=false from rfl,Bool.and_false,Bool.false_and]
  rfl

private theorem declarations (v : View) (src : ByteArray) (ws : Words)
    (fields : ∀ i<v.segments.size, v.format.field (emit src ws) v.format.program (v.phBase i)=
      v.format.field src v.format.program (v.phBase i)) :
    v.dynamicExtents (emit src ws) v.pht.pos = v.dynamicExtents src v.pht.pos := by
  have rows := Array.map_congr_left (xs := Array.range v.segments.size)
    (fun i hi => fields i (by simpa using hi))
  have z := congrArg (fun rs : Array (Slot → Nat) => rs.filterMap fun r =>
    if r .kind == 2 then some (Span.mk (r .address) (r .fileSize)) else none) rows
  simpa only [View.dynamicExtents,View.phBase,Array.filterMap_map,Function.comp_apply] using z

private theorem machine_same (h : ModeVirtual.HeaderSource src ws) (seen : view src=.ok v) :
    v.format.field (emit src ws) v.format.header 0 .machine=v.format.field src v.format.header 0 .machine := by
  have hv : v=h.model := Except.ok.inj (seen.symm.trans h.source)
  subst v
  exact congrFun (ModeVirtual.fields src ws ⟨0,h.f.header.size⟩ h.headerKeep (by simpa using h.fits.sizeFit)
    h.f h.f.header 0 (by simp) (by simp)) Slot.machine

structure Result (src : ByteArray) (ws : Words) (f : Format) where
  tables : Array (RelocationTable × Bool)
  before : relocationViews src View.i386ProgramRoles sample = .ok (f,[tables])
  after : relocationViews (emit src ws) View.i386ProgramRoles sample = .ok (f,[tables])
  retained : retainRuntimeRelocations src (emit src ws) = .ok ()

def sourceWith {src text : ByteArray} {tag : Nat} (s : ModeWitness.Source src text tag)
    (cap : ModeVirtual.Capture s) (h : ModeVirtual.HeaderSource src s.ws) :
    Except String (Result src s.ws s.v.format) := do
  let v := s.v
  let ws := s.ws
  let some d := (v.dynamicExtents src v.pht.pos)[0]? | throw "missing original relocation DYNAMIC"
  let ⟨area,selected⟩ ← mark (v.backing src d.pos (d.len/v.format.dynamic.size*v.format.dynamic.size))
  let ⟨old,srcRead⟩ ← mark (v.format.rows src area)
  let some i := (List.finRange s.roles.length).find? (fun i => s.roles[i].table==area && s.roles[i].rows==old)
    | throw "original relocation DYNAMIC outside the planned physical roles"
  if hmode : tag=15 ∨ tag=29 then
   if matchesRole : s.roles[i].table=area ∧ s.roles[i].rows=old then
    if extents : v.dynamicExtents src v.pht.pos=#[d] then
     if nonempty : d.len≠0 then
      if machine : v.format.field src v.format.header 0 .machine=8 then
       if lic : Licensed src ws (supports v src old) then
        let ⟨ts,seen⟩ ← mark (v.observeRelocationRows src none old sample)
        have same (a n : Nat) : v.backing (emit src ws) a n = v.backing src a n :=
          Patchelf.Research.SonameAllocation.planned_backing v _ _ _ emit_size (h.programs s.seen) a n
        have numeric := machine_same h s.seen
        have outExt := (declarations v src ws (h.programs s.seen)).trans extents
        have actual : v.format.rows (emit src ws) area=.ok (old.map (ModeSource.tagOnly tag)) := by
          simpa only [matchesRole.1,matchesRole.2] using s.rows i
        have srcActive : v.activeRuntimeRows src d.pos d.len none=.ok old := by
          unfold View.activeRuntimeRows
          simp only [View.runtimeOrigin,selected,pure_bind,srcRead]
          rfl
        have dstActive : v.activeRuntimeRows (emit src ws) d.pos d.len none=.ok (old.map (ModeSource.tagOnly tag)) := by
          unfold View.activeRuntimeRows
          simp only [View.runtimeOrigin,same,selected,pure_bind,actual]
          rfl
        have eq := observe_eq v src (emit src ws) old (old.map (ModeSource.tagOnly tag)) sample
          (coords old hmode) (framed_bytes v src ws old lic same)
        have a := direct v src d old s.seen (pages v src machine) extents nonempty srcActive seen
        have b := direct v (emit src ws) d _ cap.freshView (pages v _ (numeric.trans machine)) outExt nonempty dstActive (eq.symm.trans seen)
        return ⟨ts,a,b,retain_eq_sample v.format ts a b⟩
  throw "missing original relocation format, backing or record permission"
def source {src text : ByteArray} {tag : Nat} (s : ModeWitness.Source src text tag)
    (cap : ModeVirtual.Capture s) : Except String (Result src s.ws s.v.format) := do
  sourceWith s cap cap.headerSource
end ModeRelocations
#print axioms ModeRelocations.sourceWith
