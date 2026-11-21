import SourceLayout
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
private theorem scan (xs : List α) (step : α → Unit → Except String (ForInStep Unit))
    (good : ∀ i∈xs, step i ()=.ok (.yield ())) : forIn xs () step=.ok () := by
  obtain ⟨z,h,_⟩ := listOk xs step (fun _ => True) (fun x hx _ _ => ⟨(),good x hx,trivial⟩) () trivial
  cases z; exact h
theorem loads_clear (o : Origins) (b text : ByteArray) (page : Nat) (roles : ∀ i : Fin o.v.segments.size, o.clear b text page i) :
    (forIn [:o.v.segments.size] () fun i _ => do
      if i != o.load && o.prog b i .kind==1 then
        for g in [page,max page (max (o.owner b .alignment) (o.prog b i .alignment))] do
          let p := o.prog b i
          let lo := p .address/g*g
          let hi := Layout.roundUp (p .address+p .memorySize) g
          need (!(o.va b text).overlaps ⟨lo,hi-lo⟩) "rounded LOAD collision"
      return ForInStep.yield () : Except String Unit)=.ok () := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply scan
  intro i mem
  have inside : i<o.v.segments.size := by simpa [Std.Legacy.Range.size] using mem
  split
  · rename_i hit
    simp only [Bool.and_eq_true,ne_eq,bne_iff_ne,beq_iff_eq] at hit
    have no := roles ⟨i,inside⟩ hit.1 hit.2
    let pg := o.prog b i
    let step := fun (g : Nat) (_ : Unit) => do
      let lo := pg .address/g*g
      let hi := Layout.roundUp (pg .address+pg .memorySize) g
      need (!(o.va b text).overlaps ⟨lo,hi-lo⟩) "rounded LOAD collision"
      return ForInStep.yield ()
    have checked := scan [page,max page (max (o.owner b .alignment) (pg .alignment))] step (by
      intro g hg; dsimp only [step,pg]
      rw [no g hg]; rfl)
    change (forIn _ () step >>= fun _ => pure (ForInStep.yield ()))=_
    rw [checked]; rfl
  · rfl
end Patchelf.Research.Growth
