import Patchelf.Elf.Adapter
open Patchelf.Elf Patchelf.Elf.Adapter
namespace FixedOrigin.GrowingNames.Transport
def retagValue (v : UInt64) (d : DynEntry) : DynEntry :=
  if d.tag = .runpath then {d with value := v} else d
private def liftState (pool : StringSection) (v : UInt64) (s : PatchState old) : PatchState pool :=
  ⟨s.result.map (retagValue v), s.typedNeededIdx,s.flags1Applied,s.debugApplied,
    s.rpathApplied,s.runpathApplied,s.sonameApplied,retagValue v s.nullEntry⟩
set_option linter.unusedSimpArgs false
private theorem stepRun (old new : StringSection) (d : DynamicSection old)
    (grow : old.size ≤ new.size) (off : Fin new.size) (rp : d.rpath = none)
    (oldOff : Fin old.size) (run : d.runpath = some oldOff)
    (s : PatchState old) (r : DynEntry) :
    patchStep ((d.rebase grow).setRpathTag false off) (liftState new off.val.toUInt64 s) r =
      liftState new off.val.toUInt64 (patchStep d s r) := by
  rcases r with ⟨tag,val⟩
  cases tag
  case needed =>
    let t := (d.rebase grow).setRpathTag false off
    let oldS := liftState new off.val.toUInt64 s
    change patchStep t oldS _ = _
    have hk : (oldS.typedNeededIdx < t.needed.size) ↔ s.typedNeededIdx < d.needed.size := by
      simp [oldS,t,liftState,DynamicSection.rebase,DynamicSection.setRpathTag]
    by_cases k : s.typedNeededIdx < d.needed.size
    · simp only [patchStep,dif_pos k,dif_pos (hk.mpr k)]
      simp [oldS,t,liftState,DynamicSection.rebase,DynamicSection.setRpathTag,Array.map_push,retagValue]
      rfl
    · simp only [patchStep,dif_neg k,dif_neg (mt hk.mp k)]
      rfl
  all_goals try (solve | simp [patchStep,DynamicSection.rebase,DynamicSection.setRpathTag,liftState,rp,run,Array.map_push,retagValue])
  case soname =>
    cases h : d.soname <;> simp [h,patchStep,DynamicSection.rebase,DynamicSection.setRpathTag,liftState,rp,run,Array.map_push,retagValue]
  case flags1 =>
    cases h : d.flags1 <;> simp [h,patchStep,DynamicSection.rebase,DynamicSection.setRpathTag,liftState,rp,run,Array.map_push,retagValue]
  case debug =>
    cases h : d.debug <;> simp [h,patchStep,DynamicSection.rebase,DynamicSection.setRpathTag,liftState,rp,run,Array.map_push,retagValue]

private theorem unlessOther (a : Bool) (xs : Array DynEntry) (tag : DynTag)
    (other : tag ≠ .runpath) (val : Option UInt64) (v : UInt64) :
    appendUnless a (xs.map (retagValue v)) tag val = (appendUnless a xs tag val).map (retagValue v) := by
  cases a <;> cases val <;> simp [appendUnless,Array.map_push,retagValue,other]
private theorem unlessRun (a : Bool) (xs : Array DynEntry) (o v : UInt64) :
    appendUnless a (xs.map (retagValue v)) .runpath (some v) =
      (appendUnless a xs .runpath (some o)).map (retagValue v) := by
  cases a <;> simp [appendUnless,Array.map_push,retagValue]

theorem patchRun {old new : StringSection} (raw : Array DynEntry) (d : DynamicSection old)
    (grow : old.size ≤ new.size) (off : Fin new.size) (rp : d.rpath = none)
    (oldOff : Fin old.size) (run : d.runpath = some oldOff)
    (balanced : d.needed.size ≤ (raw.foldl (patchStep d) (patchInit old)).typedNeededIdx) :
    patchDynamicEntries raw ((d.rebase grow).setRpathTag false off) =
      (patchDynamicEntries raw d).map (retagValue off.val.toUInt64) := by
  let t := (d.rebase grow).setRpathTag false off
  let st := raw.foldl (patchStep d) (patchInit old)
  let v := off.val.toUInt64
  have folded : raw.foldl (patchStep t) (patchInit new) = liftState new v st := by
    apply Adapter.Array.foldl_rel (fun a b => a = liftState new v b)
    · intro a b r eq
      rw [eq]
      exact stepRun old new d grow off rp oldOff run b r
    · simp [patchInit,liftState,retagValue]
  change d.needed.size ≤ st.typedNeededIdx at balanced
  have surp : d.needed.size - st.typedNeededIdx = 0 := Nat.sub_eq_zero_of_le balanced
  have son : t.soname.map (·.val.toUInt64) = d.soname.map (·.val.toUInt64) := by
    cases h : d.soname <;> simp [t, DynamicSection.setRpathTag, DynamicSection.rebase,h]
  change patchDynamicEntries raw t = _
  simp only [patchDynamicEntries,folded]
  have oo : d.runpath.map (·.val.toUInt64) = some oldOff.val.toUInt64 := by simp [run]
  have nn : t.runpath.map (·.val.toUInt64) = some v := rfl
  have nad : t.rpath.map (·.val.toUInt64) = none := rfl
  have oldr : d.rpath.map (·.val.toUInt64) = none := by simp [rp]
  have nLen : t.needed.size = d.needed.size := by simp [t,DynamicSection.setRpathTag,DynamicSection.rebase]
  have tflags : t.flags1 = d.flags1 := rfl
  have tdebug : t.debug = d.debug := rfl
  simp only [show raw.foldl (patchStep d) (patchInit old) = st from rfl]
  simp only [liftState,appendSurplusNeeded,nLen,surp,List.range_zero,List.foldl_nil,
    son,oo,nn,v,nad,oldr,tflags,tdebug]
  simp only [unlessOther _ _ _ (by decide : DynTag.flags1 ≠ .runpath),
    unlessOther _ _ _ (by decide : DynTag.debug ≠ .runpath),
    unlessOther _ _ _ (by decide : DynTag.rpath ≠ .runpath),unlessRun (o := oldOff.val.toUInt64),
    unlessOther _ _ _ (by decide : DynTag.soname ≠ .runpath),Array.map_push]
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.patchRun
