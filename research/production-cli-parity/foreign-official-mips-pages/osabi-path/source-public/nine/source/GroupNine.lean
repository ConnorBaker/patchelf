import NineVersions
import HeaderResource
import ModePublishedRoles
open Patchelf Elf ClassView StoredNeeded ModeVersions ModeVirtual OsAbiCheck
namespace GroupNine

theorem combined (src : ByteArray) (code : UInt8) (fit : 7<src.size) (ws : Words) :
    emit src (ws ++ words code) = emit (src.set! 7 code) ws := by
  simp only [emit,List.foldr_append]
  change emit (emit src (words code)) ws=_
  rw [emit_header _ _ fit]
  rfl

def withReading {α : Type} (h : Resource src code) (s : ModeWitness.Source (src.set! 7 code) text tag)
    (cap : Capture s)
    (k : (q : ModeWitness.Scene src text tag) → Reading q →
      emit src q.ws=emit (src.set! 7 code) s.ws → Except String α) : Except String α := do
  let ⟨q,plan⟩ ← ModeWitness.scene src text tag (s.ws ++ words code)
  have bytes : emit src q.ws = emit (src.set! 7 code) s.ws := by rw [plan,combined _ _ h.fit]
  have oldV : q.v=h.v := Except.ok.inj (q.seen.symm.trans h.seen)
  have newV : s.v=h.v := Except.ok.inj (s.seen.symm.trans h.fresh)
  have sameV : s.v=q.v := newV.trans oldV.symm
  have stageFields (i : Nat) (hi : i<q.v.sections.size) :
      q.v.format.field (src.set! 7 code) q.v.format.sectionTable (q.v.shBase i) =
      q.v.format.field src q.v.format.sectionTable (q.v.shBase i) := by
    rw [oldV] at hi ⊢
    exact h.section_fields i (by simpa using hi)
  have cols (i : Nat) (hi : i<q.v.sections.size) :
      q.v.format.field (emit src q.ws) q.v.format.sectionTable (q.v.shBase i) =
      q.v.format.field src q.v.format.sectionTable (q.v.shBase i) := by
    rw [bytes]
    apply Eq.trans _ (stageFields i hi)
    rw [←sameV] at hi ⊢
    exact cap.headerSource.sectionFields s.seen i hi
  have sameWorld := worlds_same src (words code) q.v (by
    intro i hi
    rw [emit_header _ _ h.fit,oldV]
    exact h.program_fields i (by simpa only [←oldV] using hi)) .both
  have fromStage := emit_header src code h.fit ▸ sameWorld
  let one := fun (w : Fin cap.worlds.length) (o : Fin cap.worlds[w].2.2.length) =>
    (ModeVirtual.role q cap.worlds[w].2.1 cap.worlds[w].2.2[o]).toOption
  if good : ∀ (w : Fin cap.worlds.length) (o : Fin cap.worlds[w].2.2.length), (one w o).isSome then
    have prog (i : Nat) (hi : i<q.v.segments.size) :
        q.v.format.field (emit src q.ws) q.v.format.program (q.v.phBase i) =
          q.v.format.field src q.v.format.program (q.v.phBase i) := by
      have h₁ := cap.headerSource.programs s.seen i (by simpa only [sameV] using hi)
      have h₂ := h.program_fields i (by simpa only [←oldV] using hi)
      rw [sameV] at h₁
      rw [←oldV] at h₂
      rw [bytes]
      exact h₁.trans h₂
    let c : Reading q := ⟨prog,cols,cap.worlds,fromStage.symm.trans (by simpa only [sameV] using cap.original),
      by rw [bytes,←sameV]; exact cap.freshView,
      by rw [bytes,←sameV]; exact cap.freshWorlds, fun w o => (one w o).get (good w o)⟩
    return ← k q c bytes
  throw "original runtime role lacks a shared source frame"
abbrev Values (src out text : ByteArray) (tag : Nat) := ∃ vs,
  mipsGrowthVersions src (some (tag,text))=.ok vs ∧ mipsGrowthVersions out none=.ok vs

def original (h : Resource src code) (s : ModeWitness.Source (src.set! 7 code) text tag)
    (cap : Capture s) (mode : tag=15 ∨ tag=29) :=
  withReading h s cap (α := PLift (Values src (emit (src.set! 7 code) s.ws) text tag ∧
      ModeCommand.Observations src (emit (src.set! 7 code) s.ws) text tag)) fun q c bytes => do
    let ⟨reads⟩ ← ModeNine.versions q c mode
    let ⟨pub⟩ ← ModeCommand.publishedRoles q c mode
    return ⟨by rw [←bytes]; exact ⟨reads,pub.2⟩⟩
end GroupNine
#print axioms GroupNine.original
