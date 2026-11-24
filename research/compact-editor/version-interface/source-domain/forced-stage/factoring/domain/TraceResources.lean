import NeededGeometry
open Editor Header Dynamic Acquisition FileReading
open private Row Row.tag geometryQuery geometryOwners geometryLoad rowsAt unique from Editor.Dynamic
namespace ResidentDomain

private theorem spanBind (b : ByteArray) (q : Query α) (k : α → Query β) :
    (q >>= k).spans b = q.spans b ++ (k (q.run b)).spans b := by
  induction q with
  | done val => rfl
  | bytes a rest ih =>
    change a :: (_ >>= k).spans b = (a :: _) ++ _
    rw [ih];rfl

abbrev trace (b : ByteArray) (r : Reading α) := r.run.spans b
private theorem traces (b : ByteArray) (r : Reading α) (k : α → Reading β) :
    trace b (r >>= k) = trace b r ++ (match eval b r with | .ok a => trace b (k a) | .error _ => []) := by
  unfold trace eval
  rw [ExceptT.run_bind,spanBind]
  cases (r.run.run b) <;> rfl

private theorem fetchTrace (b : ByteArray) (a : Area) : trace b (fetch a) = [a] := rfl
private theorem pureTrace (b : ByteArray) (v : α) : trace b (pure v) = [] := rfl
private theorem liftTrace (b : ByteArray) (v : Except String α) : trace b (liftM v) = [] := by cases v <;> rfl
private theorem fetched (b : ByteArray) (a : Area) : eval b (fetch a) = .ok (a.bytes b) := rfl
private theorem lifted (b : ByteArray) (v : Except String α) : eval b (liftM v) = v := by cases v <;> rfl

theorem stages {b tabs f dyn str active p l}
    (owners : eval b (geometryOwners tabs) = .ok (f,dyn,str))
    (rows : rowsAt f dyn.file (dyn.file.bytes b) = .ok active)
    (ptr : unique (active.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB" = .ok p)
    (len : unique (active.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ" = .ok l) :
    trace b (geometryQuery tabs) = trace b (geometryOwners tabs) ++ dyn.file ::
      trace b (geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l) := by
  rcases tabs with ⟨⟨pht,ps⟩,sht,ss⟩
  simp only [geometryQuery,traces,owners,fetchTrace,fetched,rows,liftTrace,lifted,ptr,len,pureTrace,
    List.nil_append,List.singleton_append]
  cases eval b (geometryLoad ((pht,ps),(sht,ss)) ⟨0,f.headerSize⟩ dyn str p l) <;> simp

private theorem sameSpans (q : Query α) (b out : ByteArray) (h : ∀ a ∈ q.spans b, a.bytes out = a.bytes b) :
    q.spans out = q.spans b := by
  induction q with
  | done => rfl
  | bytes a rest ih =>
    simp only [Query.spans,h a List.mem_cons_self]
    rw [ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem frameBounds (q : Query α) (b : ByteArray) (ws : Writes) (held : Fit.Local.permits q b ws = true) :
    ∀ a ∈ q.spans (emit b ws), a.stop ≤ b.size := by
  obtain ⟨same,sz⟩ := Bool.and_eq_true_iff.mp held
  have bounds (a) (ha : a ∈ q.spans b) := of_decide_eq_true (List.all_eq_true.mp sz a ha)
  rw [sameSpans q b _ (fun a ha => OldStorage.emit_keeps _ _ _ _ same ha (bounds a ha))]
  exact bounds
end ResidentDomain
