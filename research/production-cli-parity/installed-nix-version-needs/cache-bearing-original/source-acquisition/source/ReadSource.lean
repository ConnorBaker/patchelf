import LinkedAcquisition
import WorldAcquisition
open Patchelf.Elf ClassView NameWalk
namespace CacheRoles
private theorem okBind (a : α) (k : α → Except String β) : (Except.ok a >>= k) = k a := rfl
private theorem okPure (a : α) : (pure a : Except String α) = .ok a := rfl

theorem readSource {bs : ByteArray} {v : View} {sections : LinkedState} {worlds : List World} {roles : Worlds}
    (identified : identify (bs.extract 0 16) = .ok v.format)
    (active : NameWalk.active v.format bs = false)
    (selected : view bs = .ok v)
    (hasDynamic : v.segments.any (·.kind == 2) = true)
    (sectionRead : forIn v.sections (⟨#[],#[]⟩ : LinkedState) (linkedStep v bs) = .ok sections)
    (worldRead : phtWorlds v (fun i => v.format.field bs v.format.program (v.phBase i)) .both = .ok worlds)
    (roleRead : forIn worlds [] (worldStep v bs) = .ok roles) :
    pathNameSource bs = .ok (some ⟨v,sections.snd,sections.fst,roles⟩) := by
  unfold NameWalk.active at active
  simp only [pathNameSource,identified,okBind,okPure,active,Bool.false_eq_true,↓reduceIte,selected,hasDynamic]
  change (do
    let secs ← forIn v.sections (⟨#[],#[]⟩ : LinkedState) (linkedStep v bs)
    let worlds ← phtWorlds v (fun i => v.format.field bs v.format.program (v.phBase i)) .both
    let rs ← forIn worlds [] (worldStep v bs)
    pure (some (⟨v,secs.snd,secs.fst,rs⟩ : PathNameSource))) = _
  rw [sectionRead]
  simp only [okBind,worldRead,roleRead,okPure]
end CacheRoles
#print axioms CacheRoles.readSource
