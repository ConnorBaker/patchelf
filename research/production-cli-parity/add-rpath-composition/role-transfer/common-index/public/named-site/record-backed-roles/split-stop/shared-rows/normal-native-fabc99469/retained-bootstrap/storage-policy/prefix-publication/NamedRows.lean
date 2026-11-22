import TypedFields
open Patchelf Elf CLI EarlierRoot
namespace PrefixAdd
private def idx (rs : Array DynEntry) (tag : DynTag) := (rs.toList.filter (·.tag==tag)).map (·.value.toNat)
private def get (st : StringTable) (i : Nat) : Except String ByteArray :=
  match st.lookup i with | some n => .ok n | none => .error "string table index out of bounds"
private theorem named (rs : e.dynamic=some rows) (st : e.dynstr=some ds) (tag : DynTag) :
    Run.dynStrings e tag=(idx rows tag).mapM (get ds) := by
  simp only [Run.dynStrings,rs,st,idx,List.mapM_map,Function.comp_def,get]
  congr 1; funext x; cases ds.lookup x.value.toNat <;> rfl

structure Names (o : Original src arg dest path) (m : Model o.q) : Prop where
  run : Run.dynStrings m.elf .runpath=.ok [o.text]
  rp : Run.dynStrings m.elf .rpath=.ok []
  deps : ∀ t ∈ [DynTag.needed,.soname], ∃ ns, Run.dynStrings o.parsed.elf t=.ok ns ∧ Run.dynStrings m.elf t=.ok ns

def names (o : Original src arg dest path) (m : Model o.q) : Except String (PLift (Names o m)) := do
  let some ⟨os,old⟩ := o.parsed.elf.dynstr.attach | throw "original named string table"
  let some ⟨ns,new⟩ := m.elf.dynstr.attach | throw "assigned named string table"
  let some ⟨a,rows⟩ := o.parsed.elf.dynamic.attach | throw "original typed dynamic rows"
  let some ⟨b,more⟩ := m.elf.dynamic.attach | throw "assigned typed dynamic rows"
  let ⟨pool,plain,r,p⟩ ← needProof (ns.bytes=os.bytes++o.text.push 0 ∧ InterpSection.visible o.text=o.text ∧
    idx b .runpath=[os.bytes.size] ∧ idx b .rpath=[]) "typed RUNPATH operand is not original appended name"
  let ⟨kept⟩ ← needProof (∀ t ∈ [DynTag.needed,.soname], idx b t=idx a t ∧
      ∀ i ∈ idx a t, (os.lookup i).isSome=true) "typed import operand or source lookup differs"
  let ⟨dep,d⟩ ← marked (Run.dynStrings o.parsed.elf .needed)
  let ⟨son,s⟩ ← marked (Run.dynStrings o.parsed.elf .soname)
  have requested : ns.lookup os.bytes.size = some o.text := by
    cases ns with | mk n =>
      change n = _ at pool; subst n
      have hit := StringTable.lookup_of_stored_bytes _ _ _ (PoolAppend.countedTail os.bytes o.text)
      change (StringTable.mk _).lookup os.bytes.size=some o.text
      exact hit.trans (congrArg some plain)
  have same (t : DynTag) (mem : t∈[DynTag.needed,.soname]) :
      Run.dynStrings m.elf t = Run.dynStrings o.parsed.elf t := by
    rw [named more new,named rows old,(kept _ mem).1]
    have cong (xs : List Nat) (h : ∀ i∈xs, get ns i=get os i) : xs.mapM (get ns)=xs.mapM (get os) := by
      induction xs with
      | nil => rfl
      | cons a as ih => simp only [List.mapM_cons,h a List.mem_cons_self,ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    apply cong
    intro i hi
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((kept _ mem).2 i hi)
    have after : ns.lookup i=some v := by
      cases ns with | mk n =>
        change n = _ at pool; subst n
        exact Research.ProductionInsertion.retained_pool_read _ _ _ _ hv
    simp [get,after,hv]
  return ⟨⟨by rw [named more new,r];simp [get,requested]; rfl,
    by rw [named more new,p];rfl,by
      intro t ht
      rw [same t ht]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl
      · exact ⟨dep,d,d⟩
      · exact ⟨son,s,s⟩⟩⟩
end PrefixAdd
