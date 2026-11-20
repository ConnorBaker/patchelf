import RehomeReferences
namespace ElfDenotation.RehomeReferences
open Growth LocalRoles RoleCore DirectBoundary CheckedGapInsertion
open TypedGapInsertion GapInsertion

/-- Existing reader elects the runtime-coherent DYNSYM section and linked pool from these bytes. -/
theorem symbols_read (b : Boundary file) : SelectedSymbols.observe file = .ok b.hash.symbols := by
  simp [SelectedSymbols.observe,SelectedSymbols.read,b.imageRead,b.symbolsRead,b.symbolCellsRead,b.hashSymbols,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

private theorem gnu_names (h : GNURoleQuery.observe obs roles = .ok out) :
    out.val.symbols.map Prod.fst = obs.symbols.map Prod.fst := by
  unfold GNURoleQuery.observe at h
  split at h
  · contradiction
  · split at h
    · cases Except.ok.inj h
      simp [List.map_map,Function.comp_def,GNURoleQuery.meaning]
    · contradiction

private theorem view_names (b : Boundary src)
    {v : {view : View // view.ordered = entries b.image ∧ GNURoleQuery.Answers b.hash (GNURoleQuery.roles b.image) view.gnu}}
    (read : meaning b watch = .ok v) :
    v.val.gnu.symbols.map Prod.fst = b.hash.symbols.map Prod.fst := by
  unfold meaning at read
  simp only [Bind.bind,Except.bind] at read
  repeat' split at read
  all_goals first | contradiction | (cases Except.ok.inj read; apply gnu_names; assumption)

theorem selected_names {b : Boundary src} {a : Boundary dst} (eff : Effect b a request watch) :
    ∃ names, (SelectedSymbols.observe src).map (List.map Prod.fst) = .ok names ∧
      (SelectedSymbols.observe dst).map (List.map Prod.fst) = .ok names := by
  obtain ⟨old,new,ho,hn,same⟩ := eff
  have left := view_names b ho
  have right := view_names a hn
  have eq := congrArg (fun (v : View) => v.gnu.symbols.map Prod.fst) same
  exact ⟨_, by rw [symbols_read b]; rfl, by
    rw [symbols_read a]
    exact congrArg Except.ok (right.symm.trans (eq.trans left))⟩

theorem useful_names (placement : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp placement) watch) :
    ∃ result, TypedGapInsertion.realize src (some (.runpath,text)) = .ok result ∧
      RunpathChoice.Effect src result.val text ∧
      ∃ names, (SelectedSymbols.observe src).map (List.map Prod.fst) = .ok names ∧
        (SelectedSymbols.observe result.val).map (List.map Prod.fst) = .ok names := by
  obtain ⟨result,ok,paths⟩ := useful placement u
  obtain ⟨b,a,w,_,_,_,eff⟩ := result.property
  exact ⟨result,ok,paths,selected_names eff⟩
end ElfDenotation.RehomeReferences
