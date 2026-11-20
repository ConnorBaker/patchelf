import RoleDemandSource
open Patchelf.Elf ClassView StoredNeeded MappedRequirements MappedPathSet CacheFitImage
namespace FitRights
abbrev OriginCell (size : Nat) (ls : List LoadPages) (s x : Span) :=
  ∃ i : Fin s.len, ∃ p, initialOffset ls size (s.pos+i.val) = .ok (some p) ∧ x = ⟨p,1⟩

macro "scan_cells" h:ident item:ident "(" sz:term "," ls:term ")" pred:term : tactic => `(tactic| (
  obtain ⟨result,scan,ret⟩ := stepOk $h
  cases ret
  apply loop _ _ _ (fun rs => $item ∈ rs) (fun span => OriginCell $sz $ls span $item) _ $pred scan
  intro span hs acc z h
  obtain ⟨rs,walk,ret⟩ := stepOk h
  cases ret; refine ⟨_,rfl,fun entry => ?_⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at walk
  apply loop _ _ _ (fun rs => $item ∈ rs)
    (fun i => ∃ p, initialOffset $ls $sz (span.pos+i) = .ok (some p) ∧ $item = ⟨p,1⟩) _ _ walk
  · intro i hi acc z h
    obtain ⟨off,located,h⟩ := stepOk h
    cases off <;> cases h <;> refine ⟨_,rfl,?_⟩
    · rintro (old|⟨_,eq,_⟩)
      · exact old
      · rw [located] at eq
        cases eq
    · rintro (old|⟨_,eq,ident⟩)
      · exact List.mem_cons_of_mem _ old
      · rw [located] at eq
        cases eq; exact List.mem_cons.mpr (.inl ident)
  · rcases entry with old | ⟨i,p,h,e⟩
    · exact .inl old
    · exact .inr ⟨i.val,by simp [i.isLt],p,h,e⟩))

private theorem stepCell {role : PathNameRole} (hit : rawStep src v role xs = .ok (.yield ys))
    (actual : demandRows v src role.layers role.rows role.pool = .ok es) (member : e ∈ es)
    (addr : dynamicValue role.rows 5 "ambiguous pool" "missing pool" = .ok va)
    (origin : v.runtimeOrigin (some role.layers) src va role.pool.size = .ok pool)
    (needed : x ∈ versionNameSpans pool e.providerIndex e.provider e.occurrences ∨
      ∃ z ∈ e.reads, OriginCell src.size role.layers z x) : x ∈ ys := by
  unfold rawStep versionStep at hit
  simp only [actual,bind,pure,Except.bind,Except.pure] at hit
  have nonempty : es.isEmpty = false := by cases es <;> simp_all
  simp only [nonempty,Bool.not_false,↓reduceIte,addr,origin] at hit
  obtain ⟨⟨reads,spans⟩,initial,rest⟩ := stepOk hit
  have start : x ∈ reads ∨ ∃ z ∈ spans, OriginCell src.size role.layers z x := by
    apply loop _ _ _ (fun p => x ∈ p.fst ∨ ∃ z ∈ p.snd, OriginCell src.size role.layers z x)
      (fun item => item=e) _ (.inr ⟨_,member,rfl⟩) initial
    intro item hm acc z h
    cases h; refine ⟨_,rfl,?_⟩
    rintro ((old|⟨s,hs,os⟩)|rfl)
    · exact .inl (List.mem_append_right _ old)
    · exact .inr ⟨s,List.mem_append_right _ hs,os⟩
    · rcases needed with name | ⟨s,hs,os⟩
      · exact .inl (List.mem_append_left _ name)
      · exact .inr ⟨s,List.mem_append_left _ hs,os⟩
  dsimp only at rest
  split at rest
  · obtain ⟨_,_,h⟩ := stepOk rest
    obtain ⟨_,_,h⟩ := stepOk h
    scan_cells h x (src.size, role.layers) (start.imp_right (fun ⟨z,h,o⟩ => ⟨z,List.mem_cons_of_mem _ h,o⟩))
  · scan_cells rest x (src.size, role.layers) start

theorem enrolled_cell (run : versionResources src s = .ok rs) (world : (page,roles) ∈ s.worlds)
    (picked : r ∈ roles) (entries : demandRows s.view src r.layers r.rows r.pool = .ok es) (member : e ∈ es)
    (addr : dynamicValue r.rows 5 "ambiguous pool" "missing pool" = .ok va)
    (origin : s.view.runtimeOrigin (some r.layers) src va r.pool.size = .ok pool)
    (needed : x ∈ versionNameSpans pool e.providerIndex e.provider e.occurrences ∨
      ∃ z ∈ e.reads, OriginCell src.size r.layers z x) : x ∈ rs := by
  rw [versionSteps] at run
  obtain ⟨_,_,walk⟩ := stepOk run
  apply loop _ _ _ (fun l => x ∈ l) (fun w => r ∈ w.2) _ (.inr ⟨_,world,picked⟩) walk
  intro w hm acc z step
  obtain ⟨out,tr,ret⟩ := stepOk step
  cases ret
  refine ⟨_,rfl,fun active => ?_⟩
  apply loop _ _ _ (fun l => x ∈ l) (fun role => role=r) _ _ tr
  · intro role hm a z h
    obtain ⟨out,rfl,keeps⟩ := keepStep (r:=x) h
    refine ⟨out,rfl,?_⟩
    rintro (old|rfl)
    · exact keeps old
    · exact stepCell h entries member addr origin needed
  · rcases active with h|h
    · exact .inl h
    · exact .inr ⟨r,h,rfl⟩
end FitRights
