import RelocationNames

namespace ElfDenotation.RelocationNames
open Growth LocalRoles RuntimeSymbolBindings TypedRelocations
-- Two explicit policies share this reader.
set_option linter.concreteInstances false
variable [QueryPolicy]

def ordinals (rows : List (Row .rela)) :=
  (rows.filter QueryPolicy.queries).map (·.rawSymbol.toNat)

def agreesAt (src dst : Buffer) (oi ni : Input) (os ns : Symbols) (n : Nat) :=
  ∃ a b, readDemand src oi os n = .ok a ∧ readDemand dst ni ns n = .ok b ∧
    (a.ordinal,a.cell.semanticName) = (b.ordinal,b.cell.semanticName)

omit [QueryPolicy] in
private theorem walk (ns : List Nat) (pointwise : ∀ n ∈ ns, agreesAt src dst oi ni os ss n) :
    ∃ old new, ns.mapM (readDemand src oi os) = .ok old ∧
      ns.mapM (readDemand dst ni ss) = .ok new ∧ names old = names new := by
  induction ns with
  | nil => exact ⟨[],[],rfl,rfl,rfl⟩
  | cons n ns ih =>
    obtain ⟨a,b,ha,hb,hn⟩ := pointwise n List.mem_cons_self
    obtain ⟨as,bs,has,hbs,heq⟩ := ih (fun x hx => pointwise x (List.mem_cons_of_mem _ hx))
    exact ⟨a::as,b::bs,by simp [List.mapM_cons,ha,has,Bind.bind,Except.bind,Pure.pure,Except.pure],
      by simp [List.mapM_cons,hb,hbs,Bind.bind,Except.bind,Pure.pure,Except.pure],
      by simpa only [names,List.map_cons,List.cons.injEq] using And.intro hn heq⟩

theorem read_observed_names
    (ok : oldRows.all QueryPolicy.supported = true) (newOk : newRows.all QueryPolicy.supported = true)
    (same : ordinals oldRows = ordinals newRows)
    (pointwise : ∀ n ∈ ordinals oldRows, agreesAt src dst oi ni os ss n) :
    ∃ old new, readDemands src oi os oldRows = .ok old ∧
      readDemands dst ni ss newRows = .ok new ∧ names old = names new := by
  obtain ⟨a,b,ha,hb,hn⟩ := walk _ pointwise
  rw [same] at hb
  refine ⟨a,b,?_,?_,hn⟩
  · simpa only [readDemands,ok,require,ite_true,pure_bind,ordinals,List.mapM_map,Function.comp_def] using ha
  · simpa only [readDemands,newOk,require,ite_true,pure_bind,ordinals,List.mapM_map,Function.comp_def] using hb

/-- The actual observation only asks each role for its ordered queried ordinals.
Row fields and mapped coordinates may change when these observable inputs agree. -/
theorem observe_names_transport
    (old : RuntimeRoles.capture src = .ok v) (new : RuntimeRoles.capture dst = .ok w)
    (oldProfile : supported v.entries = true) (newProfile : supported w.entries = true)
    (oiRead : readInput src = .ok oi) (niRead : readInput dst = .ok ni)
    (osRead : symbols src oi = .ok os) (nsRead : symbols dst ni = .ok ns)
    (frame : ∀ rows rows', (rows=mainRows v ∧ rows'=mainRows w) ∨ (rows=pltRows v ∧ rows'=pltRows w) →
      rows.all QueryPolicy.supported = true ∧ rows'.all QueryPolicy.supported = true ∧
      ordinals rows = ordinals rows' ∧ ∀ n ∈ ordinals rows, agreesAt src dst oi ni os ns n) :
    ∃ value, observe src = .ok value ∧ observe dst = .ok value := by
  obtain ⟨m,n,eqM,ptsM⟩ := frame _ _ (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨p,q,eqP,ptsP⟩ := frame _ _ (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨a,b,ha,hb,hm⟩ := read_observed_names m n eqM ptsM
  obtain ⟨c,d,hc,hd,hp⟩ := read_observed_names p q eqP ptsP
  exact ⟨(names a,names c),by simp [observe,old,oldProfile,oiRead,osRead,ha,hc,require,
    Bind.bind,Except.bind,Pure.pure,Except.pure],by simp [observe,new,newProfile,niRead,nsRead,hb,hd,
      hm,hp,require,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩
end ElfDenotation.RelocationNames
