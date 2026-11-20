import StableRemoval
import SymbolChoiceStages
namespace ElfDenotation.AppendedRemoval
open Growth LocalRoles RoleCore SymbolObservation RuntimeSymbolBindings SymbolRunpathChoice
open NameOnly.RuntimeCore RuntimeTrailingRemoval SharedDynamicFormat

theorem narrow (c : Context src) (ok : clear c writes = true) (atSlot : (slot c.runtime,16) ∈ writes) :
    clear c [(slot c.runtime,8)] = true := by
  have smaller {a n off : Nat} (h : Apart a n off 16) : Apart a n off 8 := by rcases h with h|h <;> unfold Apart <;> omega
  obtain ⟨sht,data⟩ := Bool.and_eq_true_iff.mp ok
  have table := of_decide_eq_true (List.all_eq_true.mp sht _ atSlot)
  obtain ⟨rows,names⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp data _ atSlot)
  simp only [clear,dataClear,List.all_cons,List.all_nil,Bool.and_true, Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨smaller table,smaller (of_decide_eq_true rows),?_⟩
  exact List.all_eq_true.mpr fun cell hc => decide_eq_true (smaller (of_decide_eq_true (List.all_eq_true.mp names cell hc)))

theorem context (c : Context src) (ok : clear c writes = true) (atSlot : (slot c.runtime,16) ∈ writes)
    (_frame : Framed src dst writes) (input : readInput dst = .ok (append c.runtime i))
    (transport : ∃ base : Context src, ∃ idx, Nonempty (Transport base idx dst)) :
    ∃ fresh : Context dst, fresh.runtime = append c.runtime i ∧ clear fresh [(slot c.runtime,8)] = true := by
  obtain ⟨base,idx,⟨t⟩⟩ := transport
  have same : base = c := Except.ok.inj ((capture_source base).symm.trans (capture_source c))
  subst base
  have eq := Except.ok.inj (t.current.inputRead.symm.trans input)
  refine ⟨t.current,eq,?_⟩
  simpa only [clear,dataClear,eq,t.layout,t.cells,append] using narrow c ok atSlot

/-- The inverse only requires old resources that justified the row insertion. The full-cell
    protection in the setter also protects the trailing tag's smaller write. -/
theorem plan (c : Context src) (ok : clear c writes = true) (atSlot : (slot c.runtime,16) ∈ writes)
    (frame : Framed src dst writes) (input : readInput dst = .ok (append c.runtime i))
    (got : decode owners dst c.runtime.order c.runtime.programs = .ok payload)
    (pool : payload.pool = oldPool)
    (pathless : ∀ r ∈ c.runtime.rows, retained r = true)
    (nonzero : ∀ r ∈ c.runtime.rows, r.1.val ≠ 0)
    (capacity : c.runtime.rows.length < c.runtime.owner.fileSize.val/16)
    (headerFit : 64 ≤ src.size) (fits : slot c.runtime+16 ≤ src.size) (header : 64 ≤ slot c.runtime)
    (pht : Apart c.runtime.header.phoff.val (c.runtime.header.phnum.val*56) (slot c.runtime) 16)
    (str : Apart oldPool.offset oldPool.size (slot c.runtime) 16)
    (transport : ∃ base : Context src, ∃ idx, Nonempty (Transport base idx dst)) :
    Nonempty (CommonRemoval.Plan dst) := by
  obtain ⟨fresh,eq,clear⟩ := context c ok atSlot frame input transport
  have rows := Except.ok.inj ((decode_sound owners got).1.symm.trans (CommonRemoval.stages input).2.2.2)
  have smaller {a n off : Nat} (h : Apart a n off 16) : Apart a n off 8 := by rcases h with h|h <;> unfold Apart <;> omega
  refine ⟨.trailing fresh payload c.runtime.rows (RuntimeSlot.pathRow i) (eq ▸ got) ?_ ?_⟩
  · rw [eq]
    exact ⟨rows,Or.inr rfl,pathless,nonzero,capacity,frame.1 ▸ headerFit,frame.1 ▸ fits,header,
      smaller pht,pool ▸ smaller str⟩
  · simpa only [CommonRemoval.lastWrites,eq,append,slot] using clear
end ElfDenotation.AppendedRemoval
