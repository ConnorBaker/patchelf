import Patchelf.Elf.ResolutionCache
open Patchelf.Elf Patchelf.Elf.ClassView
namespace RoleLaw
local instance : LawfulBEq ByteArray where
  rfl := by intro a; cases a with | mk x => exact beq_self_eq_true x
  eq_of_beq := by
    intro a b h
    cases a with | mk a =>
      cases b with | mk b =>
        exact congrArg ByteArray.mk (eq_of_beq (a := a) (b := b) h)

theorem checked {value : RoleNotes} {out : ByteArray} :
    (NoteFrame.byUse value).check out = .ok () ↔ roleNotes out = .ok value := by
  cases h : roleNotes out with
  | error why => simp [NoteFrame.check,h,Bind.bind,Except.bind]
  | ok actual =>
    by_cases same : actual = value
    · simp [NoteFrame.check,h,same,Bind.bind,Except.bind,pure,Except.pure]
    · simp [NoteFrame.check,h,same,Bind.bind,Except.bind]

/-- The physical owner lookup and both loader observations use only the source.
    No hypothesis refers to an emitted file, a path writer or target checks. -/
theorem prepare {src : ByteArray} {e : ElfFile} {why : String} {value : RoleNotes}
    (owner : ResolutionCache.cacheOwner src e = .error why)
    (unnamed : e.findIdxByName ResolutionCache.sectionName.toUTF8 = none)
    (observed : roleNotes src = .ok value) (emptyCache : roleNotesCacheFree value = true) :
    ResolutionCache.prepareEdit src e = .ok (src,pure,some (.byUse value)) := by
  have h : ResolutionCache.removeWithProgramMap src e = .error why := by
    simp [ResolutionCache.removeWithProgramMap,owner,Bind.bind,Except.bind]
  change e.findIdxByName ResolutionCache.sectionName.toByteArray = none at unnamed
  simp [ResolutionCache.prepareEdit,h,unnamed,observed,emptyCache,pure,Except.pure,Bind.bind,Except.bind]
#print axioms checked
#print axioms prepare
end RoleLaw
