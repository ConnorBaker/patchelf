import NormalSectionPrefix
import CallbackPool
import NeedRecordCells
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement PathVersionNeeds
open VersionSupport.PoolRecords CacheRoles CacheFitImage.TwoMode ResolutionCache.Phases
namespace FitRights

/-- Original reads at the callback's source-projected coordinates. These conditions
do not invoke the emitted version reader or any emitted string lookup. -/
def FullCells (src : ByteArray) (ws : Words) (v : View) (r t : PathNameRole) : Prop :=
  ∃ base addr n pool es, Root r base ∧
    demandRows v src r.layers r.rows r.pool = .ok es ∧
    CacheFitImage.TwoMode.poolTag t.rows 5 = .ok addr ∧ CacheFitImage.TwoMode.poolTag t.rows 10 = .ok n ∧
    v.runtimeOrigin (some t.layers) src addr n = .ok pool ∧
    (∀ e ∈ es, ∀ z ∈ e.reads, RecordAt src ws v v r t base base z.pos) ∧
    (∀ e ∈ es, NameCell src ws v r pool e.address 4 ∧
      ∀ z ∈ e.reads.tail, NameCell src ws v r pool z.pos 8)

private theorem map_ok {α β γ δ} {xs : List α} {ys : List β}
    {a : α → Except String γ} {b : β → Except String γ} {f : α → δ} {g : β → δ}
    (keys : xs.map f = ys.map g)
    (each : ∀ x y, (x,y) ∈ xs.zip ys → f x=g y → ∃ z, a x=.ok z ∧ b y=.ok z) :
    ∃ zs, xs.mapM a=.ok zs ∧ ys.mapM b=.ok zs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pure,Except.pure]
  | cons x xs ih =>
    cases ys with
    | nil => simp at keys
    | cons y ys =>
      obtain ⟨k,ks⟩ := List.cons.inj keys
      obtain ⟨z,ha,hb⟩ := each x y (by simp) k
      obtain ⟨zs,ta,tb⟩ := ih ks (by intro i j h eq; exact each i j (by simp [h]) eq)
      exact ⟨z::zs,by simp [ha,ta]; rfl,by simp [hb,tb]; rfl⟩

theorem role_format {a b : View} (fmt : a.format=b.format) (src : ByteArray) (r : PathNameRole) :
    role src a r = role src b r := by
  cases a; cases b; cases fmt; rfl

/-- Full-file production atSource, after the actual two-mode callback and the
original section-prefix producer. World lengths, order, pages and VERNEED
selectors come from the actual callback. -/
theorem callbackDemands (built : licensedBuild force producer src text dest #[file] = some p)
    (selection : sourceModePairAt (force:=force) p.val.2 p.property view' geo = .ok observedPair)
    (held : Licensed src p.val.2.b.x.val [⟨40,8⟩])
    (refs : NeedSource p.val.1.elf src p.val.2.b.g.sh p.val.2.b.n)
    (quiet : ∀ h : p.val.2.b.n < p.val.2.b.old.sections.size, p.val.2.b.old.sections[p.val.2.b.n].kind ≠ 0x6ffffffe)
    (cells : ∀ w u, (w,u) ∈ observedPair.1.worlds.zip observedPair.2.1.worlds →
      ∀ r t, (r,t) ∈ w.2.zip u.2 → needs r.rows ≠ #[] → FullCells src (p.val.2.a.f.plan.words++p.val.2.b.x.val) observedPair.1.view r t) :
    ∃ value, atSource src observedPair.1 = .ok value ∧
      atSource (emit src (p.val.2.a.f.plan.words++p.val.2.b.x.val)) observedPair.2.1 = .ok value := by
  obtain ⟨middle,_,old,after⟩ := callbackSelectors selection
  have drop : ∀ rs, (orderedRole ProducerRows.fitKey rs).map (fun w => (w.1,w.2.map Prod.snd)) =
      orderedRole (fun r => needs r.rows) rs := by
    intro rs; simp [orderedRole,ProducerRows.fitKey,List.map_map,Function.comp_def]
  have keys := old.trans ((drop _).symm.trans ((congrArg (List.map (fun w => (w.1,w.2.map Prod.snd))) after).trans (drop _)))
  obtain ⟨linked,left,right,_⟩ := normalSectionPrefix built held refs quiet observedPair.2.2.down.1 observedPair.2.2.down.2.1
  obtain ⟨before,final,_⟩ := licensedBuild_live built held refs quiet
  have fmt0 := Except.ok.inj ((selectedView observedPair.2.2.down.1).symm.trans p.val.2.b.source)
  have fmt1 := Except.ok.inj ((selectedView observedPair.2.2.down.2.1).symm.trans (by simpa only [emit_join] using p.val.2.noteWords.values.1))
  obtain ⟨worlds,a,b⟩ := map_ok (a:=CacheVersions.worldRead src observedPair.1.view)
    (b:=CacheVersions.worldRead (emit src (p.val.2.a.f.plan.words++p.val.2.b.x.val)) observedPair.2.1.view) keys (by
      intro w u mem key
      obtain ⟨page,rows⟩ := Prod.mk.inj key
      obtain ⟨ds,old,fresh⟩ := map_ok (a:=role src observedPair.1.view) (b:=role _ observedPair.2.1.view) rows (by
        intro r t hr key
        by_cases absent : needs r.rows = #[]
        · have other : needs t.rows = #[] := key.symm.trans absent
          unfold needs at absent other
          exact ⟨[],by simp [role,demandRows,absent,pure,Except.pure,bind,Except.bind],
            by simp [role,demandRows,other,pure,Except.pure,bind,Except.bind]⟩
        obtain ⟨base,addr,n,pool,es,root,seen,ca,cn,area,rec,names⟩ := cells w u mem r t hr absent
        obtain ⟨va,n',a,fa,fn',fo,bound,target⟩ := callbackPools selection u (List.of_mem_zip mem).2 t (List.of_mem_zip hr).2
        cases Except.ok.inj (fa.symm.trans ca)
        cases Except.ok.inj (fn'.symm.trans cn)
        have f : observedPair.1.view.runtimeOrigin (some t.layers) src _ _ = .ok a := fo
        cases Except.ok.inj (f.symm.trans area)
        have hroot : Root t base := key.symm.trans root
        rw [role_format (r:=t) (a:=observedPair.2.1.view) (b:=observedPair.1.view) (by simp [fmt0,fmt1,before,final])]
        exact role_cells root hroot rfl seen p.property bound target rec names)
      exact ⟨(w.1,ds),by simp [CacheVersions.worldRead,old,bind,Except.bind,pure,Except.pure],
        by simp [CacheVersions.worldRead,fresh,page,bind,Except.bind,pure,Except.pure]⟩)
  refine ⟨(linked,worlds),?_,?_⟩
  · unfold atSource
    rw [left]
    exact congrArg (fun m : Except String (List CacheVersions.Requirements) => do return (linked,←m)) a
  · unfold atSource
    rw [right]
    exact congrArg (fun m : Except String (List CacheVersions.Requirements) => do return (linked,←m)) b
end FitRights
#print axioms FitRights.callbackDemands
