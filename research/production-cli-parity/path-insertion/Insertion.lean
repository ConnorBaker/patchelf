import Patchelf.CLI.Flags

namespace Patchelf.Research.ProductionInsertion
open Elf CLI
abbrev request (s : String) (dest : Option String := none) (files : Array String := #[]) : FlagArgs :=
  {files, values := (dest.map ("--output", ·)).toList ++ [("--set-rpath",s)]}

theorem publish_insertion (src dst : ByteArray) (s : String) (dest : Option String) (files : Array String) (opts : Options) (path : System.FilePath)
    (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (source : (parse src).isOk = true)
    (target : (validateBytes dst).isOk = true)
    (candidate : ClassView.setClassPath src s.toUTF8 opts.forceRpath none (opts.pageSize.getD 4096) false = .ok dst) :
    flagFile (request s dest files) opts path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishFlagFile (request s dest files) opts path src dst) w₁ := by
  have bind_read (k : ByteArray → IO Unit) :
      (IO.FS.readBinFile path >>= k) w₀ = k src w₁ := by
    change EST.bind _ _ _ = _
    simp [EST.bind,read]
  unfold flagFile
  rw [bind_read]
  change ClassView.setClassPath src s.toByteArray opts.forceRpath none (opts.pageSize.getD 4096) false = .ok dst at candidate
  have left {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f : IO β) = f x := rfl
  have right (act : IO Unit) : (act >>= fun x => pure x) = act := by
    funext w
    change EST.bind _ _ _ = _
    unfold EST.bind
    cases act w <;> rfl
  cases dest <;> simp [request, FlagArgs.value, FlagArgs.has, List.lookup, candidate, source, target, left,right]

/-- An ordered source pool contains the request at an entry boundary.
    Offsets can also name suffixes in ELF. That larger domain is distinct
    from the existing implementation's scan of successive terminated entries. -/
inductive PoolEntry (pool : StringTable) (text : ByteArray) : Nat → Nat → Prop where
  | here {i} (found : pool.lookup i = some text) : PoolEntry pool text i i
  | next {i at_} {other : ByteArray} (found : pool.lookup i = some other) (different : other ≠ text)
      (later : PoolEntry pool text (i+other.size+1) at_) : PoolEntry pool text i at_

theorem at_source_entry {pool : StringTable} {text : ByteArray} {i at_ : Nat}
    (h : PoolEntry pool text i at_) :
    StringTable.findOffsetOf.loop pool text i = some at_ ∧
      at_ < pool.bytes.size ∧ pool.lookup at_ = some text := by
  induction h with
  | @here i found =>
    have fit : i < pool.bytes.size := by
      by_cases hi : i < pool.bytes.size
      · exact hi
      · simp [StringTable.lookup, Nat.le_of_not_gt hi] at found
    have raw := found
    simp [StringTable.lookup, Nat.not_le.mpr fit] at raw
    exact ⟨by rw [StringTable.findOffsetOf.loop]; simp [fit,raw], fit, found⟩
  | @next i idx other found different _ ih =>
    have fit : i < pool.bytes.size := by
      by_cases hi : i < pool.bytes.size
      · exact hi
      · simp [StringTable.lookup, Nat.le_of_not_gt hi] at found
    have raw := found
    simp [StringTable.lookup, Nat.not_le.mpr fit] at raw
    exact ⟨by rw [StringTable.findOffsetOf.loop]; simpa [fit,raw,different] using ih.1, ih.2⟩

theorem reuse_source_entry (pool : StringSection) (text : ByteArray) (off : Nat)
    (entry : PoolEntry pool.toTable text 0 off) :
    ∃ ix : Fin pool.size, ix.val = off ∧ pool.findOffsetOf text = some ix ∧ pool.lookup ix = some text := by
  obtain ⟨scan,lt,lookup⟩ := at_source_entry entry
  refine ⟨⟨off, lt⟩,rfl,?_,lookup⟩
  change pool.toTable.findOffsetOf text = some off at scan
  simp only [StringSection.findOffsetOf,scan,dif_pos (show off < pool.size from lt)]

/-- The typed legacy writer consumes a source-selected offset and does not
    change the pool. The path flag selects just one of the fields. -/
theorem reused_path (input : ByteArray) (e : ElfFile) (v : ValidElfFile) (s : String)
    (force : Bool) (ready : v.dynamic.isSome) (off : Nat)
    (rows : Array DynEntry) (dyn : e.dynamic = some rows)
    (noPath : rows.filter DynEntry.isRpathish = #[])
    (entry : PoolEntry v.dynstr.toTable s.toUTF8 0 off) :
    ∃ ix : Fin v.dynstr.size, ix.val = off ∧ v.dynstr.lookup ix = some s.toUTF8 ∧
      replacePath input e v force s ready =
        {v with dynamic := v.dynamic.map (·.setRpathTag force ix)} := by
  obtain ⟨ix,at_,found,reads⟩ := reuse_source_entry _ _ _ entry
  refine ⟨ix,at_,reads,?_⟩
  have absent : exclusivePath? input e v = none := by
    unfold exclusivePath?
    rw [dyn]
    change (match rows.filter _ with | #[p] => _ | _ => none) = none
    rw [noPath]
    rfl
  simp only [replacePath,absent,found]
  rfl

/-- The allocating writer's actual appended payload supports the request
    at its original pool length, independently of its destination address. -/
theorem appended_path (pool : ByteArray) (s : String) (safe : StringTable.NoNullBytes s.toUTF8) :
    (StringTable.mk (pool ++ s.toUTF8.push 0)).lookup pool.size = some s.toUTF8 := by
  have push (b : ByteArray) : b.push 0 = b ++ ⟨#[0]⟩ := by
    apply ByteArray.ext
    simp only [ByteArray.data_push, ByteArray.data_append, Array.push_eq_append]
  simpa [StringTable.append, push, ByteArray.append_assoc] using
    StringTable.append_lookup ⟨pool⟩ s safe

/-- Retain any already terminated string, including a suffix or repeated
    reference, when the class writer places further bytes after the pool. -/
theorem retained_pool_read (pool tail : ByteArray) (idx : Nat) (s : ByteArray)
    (read : (StringTable.mk pool).lookup idx = some s) :
    (StringTable.mk (pool ++ tail)).lookup idx = some s := by
  have fit : idx < pool.size := by
    by_cases h : idx < pool.size
    · exact h
    · simp [StringTable.lookup, Nat.le_of_not_gt h] at read
  have raw : StringTable.findNullFrom pool idx idx = some s := by
    simpa only [StringTable.lookup,if_neg (Nat.not_le.mpr fit)] using read
  have newFit : idx < (pool ++ tail).size := by simp; omega
  rw [StringTable.lookup, if_neg (Nat.not_le.mpr newFit)]
  suffices ∀ i, StringTable.findNullFrom pool idx i = some s →
      StringTable.findNullFrom (pool ++ tail) idx i = some s from this idx raw
  intro i
  induction i using StringTable.findNullFrom.induct pool with
  | case1 j bound zero =>
    have larger : j < pool.size + tail.size := by omega
    rw [StringTable.findNullFrom.eq_def, StringTable.findNullFrom.eq_def (bs := pool ++ tail)]
    have empty : tail.extract (idx - pool.size) 0 = {} := ByteArray.extract_eq_empty_iff.mpr (by simp)
    simp [bound,larger,ByteArray.getElem_append_left bound,zero,ByteArray.extract_append,
      Nat.sub_eq_zero_of_le (Nat.le_of_lt bound),empty]
  | case2 j bound nz ih =>
    have larger : j < pool.size + tail.size := by omega
    rw [StringTable.findNullFrom.eq_def, StringTable.findNullFrom.eq_def (bs := pool ++ tail)]
    simpa [bound,larger,ByteArray.getElem_append_left bound,nz] using ih
  | case3 j outside =>
    rw [StringTable.findNullFrom.eq_def]
    simp [outside]

/-- Carry the source occurrence through the actual ordinary allocating
    handler. This computes the encoder call and submits it to the caller;
    its emitted-byte semantics is a separate obligation. -/
theorem reused_rows (opts : Options) (input : ByteArray) (e : ElfFile) (v : ValidElfFile)
    (s : String) (off : Nat) (rows : Array DynEntry) (d : DynamicSection v.dynstr)
    (dyn : e.dynamic = some rows) (noPath : rows.filter DynEntry.isRpathish = #[])
    (adapter : Adapter.ofElfFile e = .ok v) (bound : v.dynamic = some d)
    (entry : PoolEntry v.dynstr.toTable s.toUTF8 0 off) :
    ∃ ix : Fin v.dynstr.size, ix.val = off ∧ v.dynstr.lookup ix = some s.toUTF8 ∧
      replacePathRows opts input e s = .ok (.bytes (encodeEditWith opts.pageSize e
        (Adapter.toElfFile e {v with dynamic := some (d.setRpathTag opts.forceRpath ix)}))) := by
  have ready : v.dynamic.isSome := by rw [bound]; rfl
  obtain ⟨ix,pos,read,set⟩ := reused_path input e v s opts.forceRpath ready off rows dyn noPath entry
  refine ⟨ix,pos,read,?_⟩
  simp only [replacePathRows,dyn,Option.getD_some,noPath]
  change runDynOp opts "setRpath" e _ = _
  unfold runDynOp
  rw [adapter]
  simp only
  split <;> rename_i actual
  · rw [bound] at actual
    contradiction
  · rw [set]
    simp [bound]

private theorem extend_scan {α β : Type} (xs : List α) (transport : α → α) (last : α)
    (f g : α → β → Except String (ForInStep β)) (final : β → β)
    (step : ∀ a x y, f a x = .ok (.yield y) → g (transport a) x = .ok (.yield y))
    (noStop : ∀ a x y, f a x ≠ .ok (.done y))
    (append : ∀ x, g last x = .ok (.yield (final x))) :
    ∀ x y, forIn xs x f = .ok y → forIn (xs.map transport ++ [last]) x g = .ok (final y) := by
  induction xs with
  | nil =>
    intro x y read
    have eq : x = y := Except.ok.inj read
    subst y
    simp [List.forIn_cons,append]
    rfl
  | cons a as ih =>
    intro x y read
    simp only [List.forIn_cons] at read
    cases h : f a x with
    | error why => rw [h] at read; contradiction
    | ok r =>
      cases r with
      | done z => exact False.elim (noStop a x z h)
      | yield z =>
        have rest : forIn as z f = .ok y := by simpa [h,Except.bind] using read
        simpa [List.forIn_cons,step a x z h,Except.bind] using ih z y rest

/-- DT_STRTAB and DT_STRSZ follow the relocated pool. Their numeric payloads
    are coordinates, whereas NEEDED, SONAME, RPATH and RUNPATH refer into it. -/
def movePool (addr len : Nat) (row : Nat × Nat) : Nat × Nat :=
  (row.1, if row.1 == 5 then addr else if row.1 == 10 then len else row.2)

/-- Both the section and runtime interpretations invoke this identical
    reference reader. Existing successful lookups retain their occurrence
    order and suffix meanings; the newly appended row selects the new text. -/
theorem insertion_references (pool : ByteArray) (rows : Array (Nat × Nat)) (addr : Nat) (s : String)
    (refs : Array (Nat × ByteArray)) (source : ClassView.refStrings pool rows = .ok refs)
    (force : Bool) (safe : StringTable.NoNullBytes s.toUTF8) :
    let tag := if force then 15 else 29
    ClassView.refStrings (pool ++ s.toUTF8.push 0) ((rows.map (movePool addr (pool.size + s.toUTF8.size + 1))).push (tag,pool.size)) =
      .ok (refs.push (tag,s.toUTF8)) := by
  dsimp only
  unfold ClassView.refStrings at source ⊢
  simp only [bind_pure] at source ⊢
  rw [← Array.forIn_toList] at source ⊢
  rw [Array.toList_push,Array.toList_map]
  apply extend_scan _ _ _ _ _ _ _ _ _ _ _ source
  · intro (tag,value) x y h
    dsimp [movePool] at h ⊢
    split at h <;> rename_i flag
    · rw [if_pos flag]
      have separate : (tag == 5) = false ∧ (tag == 10) = false := by
        simp only [Bool.or_eq_true,beq_iff_eq] at flag
        rcases flag with (((r|r)|r)|r) <;> subst tag <;> decide
      simp only [separate.1,separate.2,Bool.false_eq_true,if_false]
      split at h <;> rename_i orig
      · rw [retained_pool_read _ _ _ _ orig]
        exact h
      · contradiction
    · rw [if_neg flag]
      exact h
  · rintro ⟨tag,value⟩ x y
    dsimp
    split
    · split <;> intro eq <;> cases eq
    · intro eq; cases eq
  · intro x
    dsimp
    have add := appended_path pool s safe
    change (StringTable.mk (pool ++ s.toByteArray.push 0)).lookup pool.size = some s.toByteArray at add
    cases force <;> simp [add] <;> rfl

/-- Insertion is selected by the section reader on the original file.
    Rejection of its source resources still reaches the native legacy route. -/
theorem public_insertion (src dst : ByteArray) (s : String) (dest : Option String) (files : Array String)
    (opts : Options) (path : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (v : ClassView.View) (refs : Array (Nat × ByteArray)) (wire : ClassView.view src = .ok v)
    (observed : v.dynamicStrings src = .ok refs)
    (absent : refs.any (fun (t,_) => t == 15 || t == 29) = false)
    (inserted : ClassView.insertPath src s.toUTF8 opts.forceRpath none (opts.pageSize.getD 4096) false = .ok dst)
    (parsed : (parse src).isOk = true) (valid : (validateBytes dst).isOk = true) :
    flagFile (request s dest files) opts path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishFlagFile (request s dest files) opts path src dst) w₁ := by
  apply publish_insertion _ _ _ _ _ _ _ _ _ read parsed valid
  unfold ClassView.setClassPath
  rw [wire]
  change (do let refs ← v.dynamicStrings src; if refs.any _ then _ else _) = _
  rw [observed]
  change (if refs.any _ then _ else _) = _
  rw [absent]
  exact inserted
