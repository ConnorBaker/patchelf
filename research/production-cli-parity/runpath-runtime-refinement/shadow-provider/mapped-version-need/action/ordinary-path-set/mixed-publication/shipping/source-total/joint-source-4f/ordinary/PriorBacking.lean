import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf ClassView StoredNeeded
namespace Mixed
set_option linter.unusedSimpArgs false

private theorem sourceBind {m : Except String α} (h : m = .ok x) (k : α → Except String β) :
    (m >>= k) = k x := by rw [h]; rfl

/-- A different original nominal backing excludes the earlier ordinary path writer. -/
def separateBacking (src text : ByteArray) : Except String (PLift
    (∀ page keep, setClassPath src text false none page keep = .error "string pool ownership differs")) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨refs,refsRead⟩ ← marked (v.dynamicStrings src)
  match fasting : StoredRunpath.read src with
  | .ok _ => throw "outside separate class path reader"
  | .error why =>
    let ⟨dyn,hd⟩ ← marked (v.section src ".dynamic")
    let ⟨pool,hp⟩ ← marked (v.section src ".dynstr")
    let ⟨_,ds⟩ ← marked (uniqueIndex v.sections (· == pool) "string pool")
    let ⟨_,dy⟩ ← marked (uniqueIndex v.sections (· == dyn) "DYNAMIC")
    let ⟨active,ha⟩ ← marked (v.format.rows src dyn.file)
    let ⟨i,hi⟩ ← marked (replacementRow active ⟨pool.file.bytes src⟩ none text)
    let row := v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size)
    let ⟨picked,rpick⟩ ← marked (pure ((StringTable.mk (pool.file.bytes src)).lookup (row .value)) : Except String _)
    let some old := picked | throw "bad spelling"
    let ⟨back,hback⟩ ← marked (v.backing src pool.addr pool.file.len)
    if same : (old == text) = false ∧ row .tag = 29 ∧ (v.section src ".note.nixos.ldcache").isOk = false ∧
        (back == pool.file) = false ∧ linuxMips32 src = false ∧
        refs.any (fun (t,_) => t == 15 || t == 29) = true ∧ appendedPath refs 29 text = false then
      have spelling : (StringTable.mk (pool.file.bytes src)).lookup (row .value) = some old := Except.ok.inj rpick
      have replaced (page) (m : Bool) : replaceSlot src text false page (versionedMips := m) = .error "string pool ownership differs" := by
        obtain ⟨oldNe,tag,cache,backNe,_,_,_⟩ := same
        dsimp [row] at spelling tag
        unfold replaceSlot
        rw [sourceBind hv,sourceBind hd,sourceBind hp,sourceBind ds,sourceBind dy,sourceBind ha,sourceBind hi]
        dsimp only
        rw [spelling,tag]
        simp (config := { iota := true }) only [oldNe,beq_self_eq_true,Bool.false_and,Bool.true_or,
          Bool.false_eq_true,if_false,cache,Bool.not_false,need,if_true,bind,Except.bind,pure,Except.pure,
          hback,backNe,Bool.and_false,Option.isSome_none]
      have badPrep : StoredRunpath.prepare v src text = .error why := by
        unfold StoredRunpath.prepare
        rw [fasting]; rfl
      have badSet : StoredRunpath.set v src text = .error why := by
        unfold StoredRunpath.set
        rw [badPrep]; rfl
      have noCap : ∃ reason, StoredRunpath.capacitySource src = .error reason := by
        unfold StoredRunpath.capacitySource
        cases h : StoredRunpath.capacityPlan src with
        | error err => exact ⟨err,rfl⟩
        | ok cap => have contradiction := cap.source; rw [fasting] at contradiction; cases contradiction
      have capacity : ∃ reason, StoredRunpath.setWithCapacity v src text = .error reason := by
        obtain ⟨reason,bad⟩ := noCap
        exact ⟨reason,by simp [StoredRunpath.setWithCapacity,badSet,bad,bind,Except.bind]⟩
      have prior : StoredRunpath.samePath src text = false := by
        simp [StoredRunpath.samePath,StoredRunpath.observe,fasting,bind,Except.bind,Except.toOption]
      return ⟨fun page keep => by
        obtain ⟨reason,capacity⟩ := capacity
        simp [setClassPath,hv,refsRead,same.2.2.2.2.1,same.2.2.2.2.2.1,same.2.2.2.2.2.2,replaced,capacity,prior,bind,Except.bind,pure,Except.pure]⟩
    throw "outside distinct nominal backing profile"

end Mixed
#print axioms Mixed.separateBacking
