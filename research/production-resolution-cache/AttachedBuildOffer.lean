import ElfTheory.CacheBuild
open Editor Editor.Header ElfTheory CacheBuild ResolutionNote
namespace AttachedBuildOffer

/-- The old attached first-BUILD checks, with the original carrier index and elected writes. -/
def oldOffer (src desc : ByteArray) (ps : Array Entry) (i : Nat) (g : Grant) : Option ByteArray := do
  let expected ← requested (state src) desc (encode (format src) desc) i
  guard (room src g.body g.pos g.later g.held)
  let out := emit src g.writes
  let (_,after) ← (Section.rows out true).toOption
  guard (LoadMapping.agrees ps after)
  if state out = expected then some out else none

theorem same_offer (src desc : ByteArray) (d : Resources src) (g : Grant) (i : Nat)
    (site : g.origin = some i) (bounded : g.pos+g.body.size ≤ src.size) :
    (g.submit src desc d).map Subtype.val = oldOffer src desc d.dirs.1.2 i g := by
  have eq : g.resources src = room src g.body g.pos g.later g.held := by
    simp [Grant.resources,Grant.writes,room,bounded]
  cases hr : requested (state src) desc (encode (format src) desc) i with
  | none => simp [oldOffer,hr,Grant.submit,Grant.ready,target,site,View.schedule_eq]
  | some answer =>
    cases fresh : (Section.rows (emit src g.writes) true).toOption with
    | none => simp [oldOffer,hr,fresh,Grant.submit,Grant.ready,target,site,View.schedule_eq,guard]
    | some result =>
      rcases result with ⟨raw,programs⟩
      by_cases h : room src g.body g.pos g.later g.held <;>
        by_cases pg : LoadMapping.agrees d.dirs.1.2 programs <;>
        by_cases ans : state (emit src g.writes) = answer <;>
        simp [oldOffer,hr,fresh,Grant.submit,Grant.ready,target,site,View.schedule_eq,eq,h,pg,ans,Ne.symm,guard] at * <;> rfl

end AttachedBuildOffer
