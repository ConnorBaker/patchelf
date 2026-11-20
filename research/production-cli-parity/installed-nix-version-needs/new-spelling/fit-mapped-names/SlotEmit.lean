import SlotVersion
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
namespace VersionSupport.PoolRecords

def recordOK (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages)
    (base : Nat) (span : Span) : Bool :=
  match v.runtimeOrigin (some layers) src span.pos 16 with
  | .error _ => false
  | .ok area => decide (base ≤ span.pos ∧ span.pos % 4 = 0 ∧
      span.pos+16 ≤ 256^v.format.word ∧ Licensed src ws [area])

def recordsOK (v : View) (src : ByteArray) (ws : Words) (r : PathNameRole)
    (base : Nat) (entries : List DemandEntry) : Bool :=
  entries.all fun e => e.reads.all (recordOK v src ws r.layers base)

private theorem backing (v : View) (src : ByteArray) (ws : Words)
    (r t : PathNameRole) (hl : t.layers = r.layers) (base : Nat) (span : Span)
    (pass : recordOK v src ws r.layers base span = true) :
    Backed (image v src r base) (image v (emit src ws) t base) span := by
  cases orig : v.runtimeOrigin (some r.layers) src span.pos 16 with
  | error e => simp [recordOK,orig] at pass
  | ok area =>
    obtain ⟨lo,align,bound,lic⟩ := (by simpa [recordOK,orig] using pass :
      base ≤ span.pos ∧ span.pos % 4 = 0 ∧ span.pos+16 ≤ 256^v.format.word ∧ Licensed src ws [area])
    have after : v.runtimeOrigin (some r.layers) (emit src ws) span.pos 16 = .ok area := by
      simpa [View.runtimeOrigin] using orig
    have addr : base + (span.pos-base) = span.pos := by omega
    refine ⟨lo,?_,?_,?_⟩
    · simpa [translate,image,addr] using align
    · simpa [translate,image,addr] using bound
    · simp [translate,image,addr,Image.read,hl,View.runtimeBytes,orig,after,emit_read lic (by simp : area ∈ [area]),pure,Except.pure]

theorem Slot.role_emit (s : Slot) (v : View) (src : ByteArray) (ws : Words)
    (r t : PathNameRole) (base : Nat) (es : List DemandEntry)
    (root : Root r base) (rows : t.rows.filter (·.1 == 0x6ffffffe) = r.rows.filter (·.1 == 0x6ffffffe))
    (layers : t.layers = r.layers) (pool : t.pool = (s.pool ⟨r.pool⟩).bytes)
    (seen : readDemandChain v src r.layers ⟨r.pool⟩ base = .ok es)
    (fits : s.fits ⟨r.pool⟩) (names : s.namesOK (image v src r base) es = true)
    (records : recordsOK v src ws r base es = true) :
    PathVersionNeeds.role (emit src ws) v t = .ok (es.map fun e => PathVersionNeeds.demand e.provider e.requirement) := by
  have eq := s.role (image v src r base) (image v (emit src ws) t base) r t rfl rfl
    root (rows.trans root) rfl (by simp [image]) seen fits names (by simp [image,pool])
    (fun e mem span hit => backing v src ws r t layers base span
      (List.all_eq_true.mp (List.all_eq_true.mp records e mem) span hit))
  change PathVersionNeeds.role (emit src ws) v t = PathVersionNeeds.role src v r at eq
  rw [eq]
  have original : demandRows v src r.layers r.rows r.pool = .ok es := by
    unfold demandRows
    rw [root]
    exact seen
  simp [PathVersionNeeds.role,original,bind,Except.bind,pure,Except.pure]

end VersionSupport.PoolRecords
#print axioms VersionSupport.PoolRecords.Slot.role_emit
