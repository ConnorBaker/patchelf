import Patchelf.Elf.NeededReplacement
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded

namespace VersionWord
local instance : ReflBEq ByteArray where
  rfl := by intro b; cases b with | mk data => exact beq_self_eq_true data

private theorem table_eq (a b : MappedVersym.Table) (h : a.meaning = b.meaning) :
    (a.symbols == b.symbols && a.names == b.names) = true ∧ (a.indices != b.indices) = false := by
  obtain ⟨x,y,z⟩ : a.symbols = b.symbols ∧ a.names = b.names ∧ a.indices = b.indices := by simpa [MappedVersym.Table.meaning] using h
  simp [x,y,z,bne]

theorem restore_same_pair {src dst : ByteArray} {oldV v : View}
    {a b c d : MappedVersym.Table}
    (source : view src = .ok oldV) (before : MappedVersym.roles oldV src = .ok [some a,some b])
    (header : view dst = .ok v) (pages : v.i386Pages dst = some ls)
    (program : v.i386ProgramRoles dst ls = .ok [p,q])
    (main : MappedVersym.atRole v dst ls p = .ok (some c))
    (opened : MappedVersym.atRole v dst ls q = .ok (some d))
    (lc : a.meaning = c.meaning) (rc : b.meaning = d.meaning) :
    MappedVersym.restore src dst = .ok dst := by
  obtain ⟨left,i⟩ := table_eq a c lc
  obtain ⟨right,j⟩ := table_eq b d rc
  simp only [Bool.and_eq_true] at left right
  simp [MappedVersym.restore,source,before,header,pages,program,pure,Except.pure,
    Bind.bind,Except.bind,need,List.forIn_cons,main,opened,left,right,i,j]

theorem emitted_check {src dst : ByteArray} {a b c d : MappedVersym.Table}
    (source : view src = .ok oldV) (before : MappedRequirements.roles oldV src = .ok beforeNeed)
    (versions : MappedVersym.roles oldV src = .ok [some a,some b])
    (header : view dst = .ok v) (pages : v.i386Pages dst = some ls)
    (program : v.i386ProgramRoles dst ls = .ok [p,q])
    (main : MappedVersym.atRole v dst ls p = .ok (some c))
    (opened : MappedVersym.atRole v dst ls q = .ok (some d))
    (left : MappedRequirements.atRole v dst ls p = .ok [x])
    (right : MappedRequirements.atRole v dst ls q = .ok [y])
    (lc : a.meaning = c.meaning) (rc : b.meaning = d.meaning)
    (rename : (MappedRequirements.meaning beforeNeed pairs == MappedRequirements.meaning [[x],[y]] []) = true) :
    MappedRequirements.check src dst pairs = .ok () := by
  have newV : MappedVersym.roles v dst = .ok [some c,some d] := by
    simp [MappedVersym.roles,pages,program,List.mapM_cons,main,opened,bind,Except.bind,pure,Except.pure]
  have newR : MappedRequirements.roles v dst = .ok [[x],[y]] := by
    simp [MappedRequirements.roles,pages,program,List.mapM_cons,left,right,bind,Except.bind,pure,Except.pure]
  simp [MappedRequirements.check,source,before,versions,header,newV,newR,need,lc,rc,rename,
    Bind.bind,Except.bind,pure,Except.pure]

end VersionWord
