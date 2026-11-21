import RoleConsequence
open Patchelf.Elf ClassView ClassView.NeededRoleRows StoredNeeded NeededReplacement MappedRequirements ProviderSource VersionWord.Joint
namespace ProviderSuffix
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private theorem bound {x : Except String α} {k : α → Except String β} (h : x >>= k = .ok y) :
    ∃ z, x=.ok z ∧ k z=.ok y := by cases x <;> simp_all [bind,Except.bind]
private theorem firstTable {v : View} (h : readRole v file ls origin = .ok r) :
    v.mappedStringTable file ls origin = .ok (r.dynamic.2,r.pool) := by
  unfold readRole at h
  obtain ⟨⟨d,rows⟩,hr,h⟩ := bound h
  obtain ⟨⟨a,p⟩,hp,h⟩ := bound h
  iterate 4 obtain ⟨_,_,h⟩ := bound h
  cases h; simp [View.mappedStringTable,hr,hp,bind,Except.bind,pure,Except.pure]

private theorem electedFirst (o : Owner file) (first : o.source.roles.head? = some r) :
    o.source.view.mappedStringTable file o.source.layers o.main = .ok (r.dynamic.2,r.pool) := by
  have h := o.elected
  unfold elect at h
  simp only [o.header,o.pages,bind,Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [o.origins,List.mapM_cons,List.mapM_nil,bind,Except.bind,pure,Except.pure] at h
  split at h <;> try contradiction
  rename_i a ra
  split at h <;> try contradiction
  split at ra <;> try contradiction
  rename_i firstRole seen
  split at ra <;> try contradiction
  cases ra
  have hs := congrArg (fun x : Option Source => x.bind (fun y => y.roles.head?)) (Except.ok.inj h)
  simp only [Option.bind_some,List.head?_cons,first] at hs
  exact (Option.some.inj hs) ▸ firstTable seen

private theorem electedNames (o : Owner file) (read : observeRows file = .ok (l::n::ns)) :
    o.source.view.mappedRefsWith file o.source.layers o.main MixedStorage.providerRef = .ok n := by
  change (view file >>= fun v => v.stringRolesWith file MixedStorage.providerRef) = _ at read
  simp only [o.header,View.stringRolesWith,bind,Except.bind,o.pages,o.origins,List.mapM_cons,List.mapM_nil,pure,Except.pure] at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  rename_i a built
  split at built <;> try contradiction
  rename_i n got
  split at built <;> try contradiction
  cases built; cases read; exact got

def conflict (before fresh : List MixedStorage.Part) (mid : Owner file) (read : observeRows file = .ok fresh)
    (text : ByteArray) (ps : List Names) : Except String (PLift (goal (some text) ps before (fresh.map (rawAction ps)) = false)) := do
  match before,fresh,has : mid.source.roles.head? with
  | oldL::oldM::oldTail,newL::names::newTail,some r =>
    match get : oldM.find? (fun x => x.1 == 0x7fffffff && x.2.isSome) with
    | some (k,some old) =>
      let some (_,i0) := r.dynamic.2.find? (fun x => x.1 == 29) | throw "missing RUNPATH"
      let some (_,j0) := r.dynamic.2.find? (fun x => x.1 == 0x7fffffff) | throw "missing FILTER"
      let d := j0-i0
      let v := visible text
      let ⟨necessary⟩ ← needProof (text.isEmpty = false ∧ d ≤ v.size ∧ v.extract d v.size ≠ old)
        "requested suffix agrees or lies past the first NUL"
      let ⟨stays⟩ ← needProof (r.dynamic.2.all (fun x =>
        (x.1 != 29 || x.2 == i0) && (x.1 != 0x7fffffff || x.2 == i0+d)) = true) "a different index pairing is available"
      return ⟨by
        cases ok : goal _ ps (oldL::oldM::oldTail) ((newL::names::newTail).map (rawAction ps)) with
        | false => rfl
        | true =>
          have kind : k = 0x7fffffff := by simpa using Array.find?_some get
          have prior : (0x7fffffff,some old) ∈ oldM := kind ▸ Array.mem_of_find?_eq_some get
          obtain ⟨i,j,hi,hj,no⟩ := renamedIndices necessary.1 necessary.2.1 necessary.2.2 ok prior (electedFirst mid has) (electedNames mid read)
          have idx := Array.all_eq_true_iff_forall_mem.mp stays _ hi
          have fil := Array.all_eq_true_iff_forall_mem.mp stays _ hj
          simp at idx fil
          exact (no (by omega)).elim⟩
    | _ => throw "missing original live FILTER"
  | _,_,_ => throw "missing elected original or projected main role"
end ProviderSuffix
#print axioms ProviderSuffix.conflict
