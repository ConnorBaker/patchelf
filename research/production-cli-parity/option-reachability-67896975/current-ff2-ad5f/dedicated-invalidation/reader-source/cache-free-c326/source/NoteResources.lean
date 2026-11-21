import NoteSafe
open Patchelf Elf ClassView StoredNeeded I386Image
namespace CacheRemoval
def allMembers (xs : List α) (P : α→Prop) (check : ∀ x, Except String (PLift (P x))) :
    Except String (PLift (∀ x∈xs,P x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x::xs =>
    let ⟨head⟩ ← check x
    let ⟨tail⟩ ← allMembers xs P check
    return ⟨by intro y hy; rcases List.mem_cons.mp hy with e|h; exact e ▸ head; exact tail y h⟩
local instance : DecidableEq LoadPages := fun a b => by
  cases a; cases b; simp only [LoadPages.mk.injEq]; infer_instance
/-- Geometry and payload resources are read from the original file. Every
surviving NOTE must denote the same source-owned address, size and alignment;
no NOTE decoder is run on the candidate. Projected page equality is an explicit
fixed-mapping realization restriction, not a cache-absence check. -/
def noteResources (src : ByteArray) (ws : Words) (v : View) :
    Except String {areas : List RuntimeNoteArea //
      runtimeNoteAreas (model src ws v.format).v src.size (model src ws v.format).ph=.ok areas ∧
      ∀ a∈areas, cacheNotesIn v.format a (a.area.bytes (emit src ws))=.ok []} := do
  let m := model src ws v.format
  let old := fun i => v.format.field src v.format.program (v.phBase i)
  let ⟨worlds,_original⟩ ← marked (checkedPages v old)
  let ⟨planned,geometry⟩ ← marked (checkedPages m.v m.ph)
  if sameWorlds : planned=worlds then
    let atRow (i : Nat) : Except String (PLift (i<m.v.segments.size → m.ph i .kind=4 → ∃ origins,
      worlds.mapM (fun ls => match pageOrigin ls ⟨m.ph i .address,m.ph i .memorySize⟩ with
        | some o => Except.ok o | _ => Except.error "mapped NOTE lacks a complete file origin")=.ok origins ∧
      ∀ o∈origins.eraseDups, (Span.mk o (m.ph i .memorySize)).within src.size ∧
        cacheNotesIn v.format ⟨i,⟨o,m.ph i .memorySize⟩,max 4 (m.ph i .alignment),origins.eraseDups.length==1⟩
          ((Span.mk o (m.ph i .memorySize)).bytes (emit src ws))=.ok [])) := do
      if hkind : m.ph i .kind=4 then
        if _owner : i<v.segments.size ∧ old i .kind=4 ∧ m.ph i .address=old i .address ∧
            m.ph i .memorySize=old i .memorySize ∧ m.ph i .alignment=old i .alignment then
          let ⟨origins,sourceOrigins⟩ ← marked (worlds.mapM fun ls =>
            match pageOrigin ls ⟨m.ph i .address,m.ph i .memorySize⟩ with
            | some o => Except.ok o | _ => Except.error "mapped NOTE lacks a complete file origin")
          let check (o : Nat) : Except String (PLift ((Span.mk o (m.ph i .memorySize)).within src.size ∧
              cacheNotesIn v.format ⟨i,⟨o,m.ph i .memorySize⟩,max 4 (m.ph i .alignment),origins.eraseDups.length==1⟩
                ((Span.mk o (m.ph i .memorySize)).bytes (emit src ws))=.ok [])) := do
            let span := Span.mk o (m.ph i .memorySize)
            if bound : span.within src.size then
              let a : RuntimeNoteArea := ⟨i,span,max 4 (m.ph i .alignment),origins.eraseDups.length==1⟩
              let ⟨notes,read⟩ ← marked (cacheNotesIn v.format a (span.bytes src))
              if empty : notes.isEmpty then
                if licence : Licensed src ws [span] then
                  return ⟨bound,by
                    rw [emit_read licence (by simp [span])]
                    exact read.trans (congrArg Except.ok (List.nil_of_isEmpty empty))⟩
                else throw "planned edits conflict with original NOTE payload"
              else throw "a surviving original NOTE contains a resolution cache"
            else throw "original NOTE payload is outside the source"
          let ⟨safe⟩ ← allMembers origins.eraseDups _ check
          return ⟨by intro _ _; exact ⟨origins,sourceOrigins,safe⟩⟩
        else throw "a surviving NOTE is not the original source owner"
      else return ⟨by intro _ h; exact False.elim (hkind h)⟩
    let ⟨rows⟩ ← allMembers (List.range m.v.segments.size) _ atRow
    have safety := noteSafe m.v src.size m.ph worlds
      (fun a => cacheNotesIn v.format a (a.area.bytes (emit src ws))=.ok [])
      (fun i hi => rows i (List.mem_range.mpr hi) hi)
    if small : m.v.segments.size<2 then
      return ⟨[],by change runtimeNoteAreas m.v src.size m.ph=.ok []; simp [runtimeNoteAreas,small,pure,Except.pure],by simp⟩
    else
      match result : noteAreasIn m.v src.size m.ph worlds with
      | .error err =>
        return False.elim (by obtain ⟨xs,eq,_⟩ := safety; rw [result] at eq; cases eq)
      | .ok areas =>
        return ⟨areas,by
          constructor
          · change runtimeNoteAreas m.v src.size m.ph=.ok areas
            unfold runtimeNoteAreas
            rw [if_neg small]
            simp only [pure,Except.pure,bind,Except.bind]
            rw [geometry,sameWorlds]
            exact result
          · obtain ⟨xs,eq,good⟩ := safety
            have same : areas=xs := Except.ok.inj (result.symm.trans eq)
            exact same ▸ good⟩
  else throw "projected NOTE mapping worlds differ from the original"
end CacheRemoval
#print axioms CacheRemoval.noteResources
