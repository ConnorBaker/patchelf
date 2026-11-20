import GroupRead
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace VersionWord
private theorem for_checks {xs : List α} {f : α → PUnit → Except String (ForInStep PUnit)}
    (h : ∀ x ∈ xs, f x .unit = .ok (.yield .unit)) :
    forIn xs PUnit.unit f = .ok .unit := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.forIn_cons,h a (by simp)]
    exact ih (fun x hx => h x (by simp [hx]))

theorem oneGroup {v : View} {bs : ByteArray} {layers : List LoadPages} {origin va pos : Nat}
    {rows : Array (Nat × Nat)} {poolBytes name : ByteArray} {poolAt : Nat}
    (selected : v.mappedStringTable bs layers origin = .ok (rows,poolAt,poolBytes))
    (tag : rows.filter (·.1 == 0x6ffffffe) = #[(0x6ffffffe,va)])
    (aligned : (va%4 == 0 && va+16 ≤ 2^32) = true)
    (hdr : v.runtimeOrigin (some layers) bs va 16 = .ok ⟨pos,16⟩)
    (provider : (StringTable.mk poolBytes).lookup (v.format.read bs (pos+4) 4) = some name)
    (reqRead : (requirement v.format ⟨pos,bs.size-pos⟩ (site pos ⟨poolBytes⟩)).run bs = .ok (req,reads))
    (support : ∀ s ∈ reads, (s.pos ≥ pos &&
      (v.runtimeOrigin (some layers) bs (va+(s.pos-pos)) s.len).toOption == some s) = true)
    (last : v.format.read bs (pos+12) 4 = 0) :
    MappedRequirements.atRole v bs layers origin = .ok [⟨site pos ⟨poolBytes⟩,name,req⟩] := by
  unfold MappedRequirements.atRole
  rw [selected]
  dsimp only [Bind.bind,Except.bind]
  rw [tag]
  dsimp
  unfold MappedRequirements.atRole.match_10
  dsimp [pure,Except.pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one,Nat.add_sub_cancel,List.range'_succ,List.forIn_cons]
  rw [aligned]
  dsimp [need,pure,Except.pure]
  rw [hdr]
  dsimp only
  rw [provider]
  dsimp only
  change (requirement _ _ (site pos _)).run bs = _ at reqRead
  rw [show (requirement v.format ⟨pos,bs.size-pos⟩ _).run bs = _ from reqRead]
  dsimp only
  rw [for_checks (xs := reads) (h := by
    intro x hx
    simp [support x hx])]
  rw [last]
  rfl
end VersionWord
