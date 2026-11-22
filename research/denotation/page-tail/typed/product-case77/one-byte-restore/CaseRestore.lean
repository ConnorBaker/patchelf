import Patchelf.Elf.FileTrailer
open Patchelf Elf FileTrailer
namespace CaseRestore
private theorem equalCopy (src b : ByteArray) (r : Interval)
    (order : r.start≤r.stop) (fit : r.stop≤b.size)
    (same : src.extract r.start r.stop=b.extract r.start r.stop) :
    src.copySlice r.start b r.start (r.stop-r.start)=b := by
  have length := congrArg ByteArray.size same
  simp only [ByteArray.size_extract] at length
  simp only [ByteArray.copySlice_eq_append,ByteArray.size_data]
  rw [show r.start+(r.stop-r.start)=r.stop by omega,same]
  rw [show r.start+min (r.stop-r.start) (src.size-r.start)=r.stop by omega]
  simp [ByteArray.extract_append_extract,order,fit]
theorem fixed (changed : (b==parts.body)=false) (raw : parse b=.ok pe)
    (bound : (ownership b pe.elf).stop≤b.size)
    (one : parts.holes.filter (hasData src)=#[r])
    (free : (ownership b pe.elf).ranges.any (fun z => r.start<z.stop && z.start<r.stop)=false)
    (order : r.start≤r.stop) (fit : r.stop≤b.size) (cut : parts.body.size≤src.size)
    (ready : src.extract r.start r.stop=b.extract r.start r.stop ∨ hasData b r=false) :
    restore src old parts b=.ok ((src.copySlice r.start b r.start (r.stop-r.start)) ++ src.extract parts.body.size src.size) := by
  have beq (x y : ByteArray) : (x==y)=true ↔ x=y := by
    change (x.data==y.data)=true ↔ _
    cases x;cases y;simp
  have suffix (w : ByteArray) : src.copySlice parts.body.size w w.size (src.size-parts.body.size)=w++src.extract parts.body.size src.size := by
    simp [ByteArray.copySlice_eq_append,show parts.body.size+(src.size-parts.body.size)=src.size by omega]
  unfold restore
  simp only [changed,Bool.false_eq_true,if_false,one]
  simp at free
  by_cases same : src.extract r.start r.stop=b.extract r.start r.stop
  · simp [raw,Except.mapError,bind,Except.bind,pure,Except.pure,show ¬(ownership b pe.elf).stop>b.size by omega,
      fit,beq,same,suffix,equalCopy _ _ _ order fit same]
    rw [if_pos free];simp [pure,Except.pure]
  · have empty := ready.resolve_left same
    simp [raw,Except.mapError,bind,Except.bind,pure,Except.pure,show ¬(ownership b pe.elf).stop>b.size by omega,
      fit,beq,same,empty,suffix]
    rw [if_pos free];simp [pure,Except.pure]
end CaseRestore
