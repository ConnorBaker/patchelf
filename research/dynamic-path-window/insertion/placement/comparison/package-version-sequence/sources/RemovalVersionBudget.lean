import PackageVersionRemoval
import RemovedRoleGeometry
namespace ElfDenotation.PackageVersions
open Growth RuntimeSymbolBindings LocalRoles CommonRemoval RelocationNames

theorem clear_inside (safe : clear items [(lo,len)] = true)
    (sub : ∀ w ∈ writes, lo ≤ w.1 ∧ w.1+w.2 ≤ lo+len) : clear items writes = true := by
  apply List.all_eq_true.mpr
  intro span m
  apply List.all_eq_true.mpr
  intro w hw
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp safe span m) (lo,len) (by simp))
  have bound := sub w hw
  apply decide_eq_true
  change span.1+span.2 ≤ lo ∨ lo+len ≤ span.1 at h
  change span.1+span.2 ≤ w.1 ∨ w.1+w.2 ≤ span.1
  omega

theorem pair_inside (permit : SharedFormat.Versions.Window → α → List Range → Bool)
    (shrinks : ∀ a r, permit a r [(lo,len)] = true → permit a r writes = true)
    (data : Option (PairRead α)) (hit : pairPermits permit data [(lo,len)] = true) :
    pairPermits permit data writes = true := by
  cases data with
  | none => rfl
  | some p =>
    exact Bool.and_eq_true_iff.mpr ⟨shrinks _ _ (Bool.and_eq_true_iff.mp hit).1,shrinks _ _ (Bool.and_eq_true_iff.mp hit).2⟩

theorem safe_inside (hit : safe s data [(lo,len)] = true)
    (sub : ∀ w ∈ writes, lo ≤ w.1 ∧ w.1+w.2 ≤ lo+len) : safe s data writes = true := by
  obtain ⟨⟨a,b⟩,d⟩ := (by simpa only [safe,Bool.and_eq_true] using hit :
    (clear [shtRange s] [(lo,len)] = true ∧ _=true) ∧ _=true)
  simp only [safe,Bool.and_eq_true]
  exact ⟨⟨clear_inside a sub,pair_inside _ (fun _ _ h => clear_inside h sub) _ b⟩,
    pair_inside _ (fun _ _ h => clear_inside h sub) _ d⟩

theorem fromRows_updated (size : Nat) (s : Input) (rows : List SectionVersions.Section) (f : Family) :
    fromRows size (updated s) rows f = fromRows size s rows f := by
  have same (tag : Nat) (a : tag ≠ 15) (b : tag ≠ 29) :
      NameOnly.RuntimeCore.selector (updated s).rows tag = NameOnly.RuntimeCore.selector s.rows tag :=
    updated_selector s tag a b
  cases f <;> simp only [fromRows,Family.tags,
    same _ (by decide : (0x6ffffffe:Nat)≠15) (by decide),
    same _ (by decide : (0x6fffffff:Nat)≠15) (by decide),
    same _ (by decide : (0x6ffffffc:Nat)≠15) (by decide),
    same _ (by decide : (0x6ffffffd:Nat)≠15) (by decide),
    same 5 (by decide) (by decide),same 10 (by decide) (by decide)]
  all_goals rfl

theorem capture_updated (file : Buffer) (s : Input) :
    captureAt file (updated s) = captureAt file s := by
  unfold captureAt
  change (do readData file (updated s) (← SectionVersions.readSections file s.order s.header)) = _
  cases rows : SectionVersions.readSections file s.order s.header with
  | error e => rfl
  | ok rs =>
    simp only [Bind.bind,Except.bind]
    unfold readData
    simp only [fromRows_updated]
    rfl

theorem removal_read (plan : Plan mid) (input : readInput mid = .ok s)
    (old : captureAt mid s = .ok data) (checked : safe s data plan.writes = true) :
    observe (realize plan).target = .ok (pairMeaning PackageNeed.meaning data.1,pairMeaning PackageDefinition.meaning data.2) := by
  obtain ⟨now,frame⟩ := actual_frame plan input
  have out := capture_frame old checked frame 0
  rw [capture_append_input] at out
  simp [observe,now,capture_updated,out,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.PackageVersions
