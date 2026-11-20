import EarlierRoles
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded
local instance : ReflBEq ByteArray where
  rfl := by rintro ⟨a⟩; exact BEq.refl a
local instance : LawfulBEq ByteArray where
  eq_of_beq := by rintro ⟨a⟩ ⟨b⟩ h; congr; exact LawfulBEq.eq_of_beq (α := Array UInt8) h

theorem notes_when_retained (hv : view src = .ok v) (os : v.linuxI386 src = true)
    (old : roleNotes src = .ok ns) (kept : retainForeignOperands src cand = .ok ()) :
    roleNotes cand = .ok ns := by
  by_cases same : src = cand
  · simpa [← same] using old
  have ne : (src == cand) = false := beq_eq_false_iff_ne.mpr same
  cases rel : retainRuntimeRelocations src cand with
  | error e => simp [retainForeignOperands,ne,hv,os,rel,Bind.bind,Except.bind,pure,Except.pure] at kept
  | ok u =>
    cases u
    cases seen : roleNotes cand with
    | error e => simp [retainForeignOperands,ne,hv,os,rel,old,NoteFrame.check,seen,Bind.bind,Except.bind,pure,Except.pure] at kept
    | ok x =>
      by_cases h : x = ns
      · simp [h]
      have wrong : (x == ns) = false := beq_eq_false_iff_ne.mpr h
      simp [retainForeignOperands,ne,hv,os,rel,old,NoteFrame.check,seen,wrong,Bind.bind,Except.bind,pure,Except.pure] at kept

theorem repair_absent (sv : view src = .ok v) (cv : view cand = .ok v)
    (pages : v.i386Pages cand = some ls) (roles : v.i386ProgramRoles cand ls = .ok [p,q])
    (old : MappedRequirements.roles v src = .ok [[],[]])
    (ep : MappedRequirements.atRole v cand ls p = .ok []) (eq' : MappedRequirements.atRole v cand ls q = .ok [])
    (vs : MappedVersym.roles v src = .ok [none,none])
    (vp : MappedVersym.atRole v cand ls p = .ok none) (vq : MappedVersym.atRole v cand ls q = .ok none)
    (sn : roleNotes src = .ok ns) (cn : roleNotes cand = .ok ns) (pairs : List Names) :
    MappedRequirements.repair src cand pairs = .ok cand := by
  have restore : MappedVersym.restore src cand = .ok cand := by
    simp [MappedVersym.restore,sv,cv,vs,pages,roles,vp,vq,need,Bind.bind,Except.bind,pure,Except.pure]
  simp [MappedRequirements.repair,sv,cv,pages,roles,old,ep,eq',sn,cn,need,Bind.bind,Except.bind,pure,Except.pure,
    emit,Except.toOption,restore]

end Patchelf.Elf.NeededReplacement
