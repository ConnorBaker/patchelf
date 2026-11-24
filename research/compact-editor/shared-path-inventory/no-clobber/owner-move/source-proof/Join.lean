import Frame
import Editor.RetainedPath
import Batteries.Tactic.OpenPrivate
open Editor
open Header (Area Entry Writes fileReaders format preserves emit)
open private moveNamed check from Editor.RetainedPath

/-- Outside DYNAMIC owners are derived from the source; agreement concerns only the proposed writes. -/
theorem original_named (src : ByteArray) (site : Section.Site) (programs : Section.Table)
    (page : Option Nat) (support : Dynamic.MemorySupport)
    (supported : Dynamic.memorySupport src programs.2 site.table.2 (some site.entry) = some support)
    (plan : Writes) (pos va : Nat)
    (spans : List Area) (enrolled : spans = fileReaders programs.2 support.ranges ++ [site.entry.file])
    (chosen : Dynamic.freshPlace src (site.entry.file.bytes src) programs.2 site.table.2
      [⟨0,(format src).headerSize⟩, programs.1,site.table.1] support spans site.entry.alignment page
        = .ok (pos,va,plan))
    (writes : Writes) (fields : writes = plan ++
      [(format src).putWord site.entry.base ((format src).rowOffset false) pos,
       (format src).putWord site.entry.base ((format src).rowAddress false) va])
    (checked : preserves src spans writes) (whole : site.entry.file.stop ≤ src.size) :
    moveNamed src site programs page = .ok (emit src writes) ∧
      site.entry.file.bytes (emit src writes) = site.entry.file.bytes src := by
  refine ⟨?_,OldStorage.emit_keeps _ _ _ _ checked (by simp [enrolled]) whole⟩
  subst spans writes
  simp [moveNamed,check,supported,chosen,checked,bind,Except.bind,pure,Except.pure]
