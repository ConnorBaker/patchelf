import LoopRights
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace FitRights
theorem prepared {s : PathNameSource} (run : prepare src s 29 false = .ok p)
    (sec : ClassView.Section) (mem : sec ∈ s.view.sections) (kind : sec.kind = 0x6ffffffe) :
    sec.file ∈ p.reads := by
  unfold prepare at run
  obtain ⟨_,_,run⟩ := stepOk run
  obtain ⟨sections,hs,run⟩ := stepOk run
  obtain ⟨programs,hp,run⟩ := stepOk run
  obtain ⟨linked,hl,run⟩ := stepOk run
  obtain ⟨worlds,hw,run⟩ := stepOk run
  obtain ⟨_,_,ret⟩ := stepOk run
  cases ret
  rw [← Array.forIn_toList] at hs hp hl
  have first : sec.file ∈ sections := by
    apply loop _ _ _ (fun rs => sec.file ∈ rs) (fun pair => pair.1=sec) _ _ hs
    · intro pair member a z h
      obtain ⟨item,i⟩ := pair
      dsimp only at h
      split at h <;> cases h
      · refine ⟨_,rfl,?_⟩
        intro h; rcases h with old | rfl
        · exact List.mem_append_right _ old
        · change item.kind = _ at kind
          simp [kind]
      · refine ⟨_,rfl,?_⟩; intro h; rcases h with old | rfl
        · exact old
        · rename_i no
          change item.kind = _ at kind
          simp [kind] at no
    · right
      obtain ⟨i,hi,atSec⟩ := Array.mem_iff_getElem.mp mem
      exact ⟨(sec,i),by simp [List.mem_zipIdx_iff_getElem?, hi, atSec],rfl⟩
  have second : sec.file ∈ programs := by
    apply keep _ _ _ (fun rs => sec.file ∈ rs) _ first hp
    intro ph member a z h
    dsimp only at h
    split at h <;> cases h <;> exact ⟨_,rfl,by simp_all⟩
  have third : sec.file ∈ linked.snd.fst := by
    apply keep _ _ _ (fun acc => sec.file ∈ acc.snd.fst) _ second hl
    intro r hr a z h
    obtain ⟨⟨sites,fixed,reads⟩,_,h⟩ := stepOk h
    cases h; exact ⟨_,rfl,List.mem_append_left _⟩
  apply keep _ _ _ (fun acc => sec.file ∈ acc.snd.fst) _ third hw
  intro world hworld a z h
  obtain ⟨result,hr,h⟩ := stepOk h
  cases h; refine ⟨_,rfl,fun old => ?_⟩
  apply keep _ _ _ (fun acc => sec.file ∈ acc.snd.fst) _ old hr
  intro r member b y hit
  obtain ⟨⟨sites,fixed,reads⟩,_,h⟩ := stepOk hit
  cases h; exact ⟨_,rfl,List.mem_append_left _⟩
end FitRights
