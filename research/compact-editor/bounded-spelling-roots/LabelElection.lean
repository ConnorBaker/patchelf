import ElfTheory.LinkedOwners
import ElfTheory.Indirect
import Init.Data.Slice.Array.Lemmas

namespace ElfTheory.LabelElection
open Editor Editor.Header Acquisition

/-- Equality to this clean spelling needs only its bytes and terminator at the
    elected offset. A shortened table can exclude a NUL present in the file. -/
theorem match_iff {src want : ByteArray} {a : Area} {i : Nat} (clean : 0 ∉ want.data) :
    Indirect.spelling (a.bytes src) i = some want ↔ i+(want.push 0).size ≤ a.len ∧
      (Area.mk (a.pos+i) (want.push 0).size).bytes src = want.push 0 := by
  simp only [Area.bytes,Area.stop,Indirect.spelling_extract_iff]
  simp only [ByteArray.size_push]
  constructor
  · rintro ⟨read,fits⟩
    exact ⟨by omega,(StringPool.lookup_wire read).2⟩
  · rintro ⟨fits,wire⟩
    refine ⟨?_,by omega⟩
    let p := a.pos+i
    let pre := src.extract 0 p
    let post := src.extract (p+(want.size+1)) src.size
    have len := congrArg ByteArray.size wire
    simp only [ByteArray.size_extract,ByteArray.size_push] at len
    have room : p+(want.size+1) ≤ src.size := by dsimp [p]; omega
    have start : pre.size = p := by simp [pre,ByteArray.size_extract]; omega
    have split : pre ++ want.push 0 ++ post = src := by
      rw [← wire]; simp [pre,post,p,Nat.max_eq_right room]
    simpa only [split,start] using StringPool.retained _ post (StringPool.allocated pre want clean)


/-- A checked NUL at the physical end makes decoding total on every admitted index. -/
theorem total {pool : ByteArray} {i : Nat} (inside : i < pool.size)
    (nul : pool[pool.size-1]? = some 0) :
    ∃ name, StringPool.lookup pool i = .ok name := by
  cases h : (pool.data.toList.drop i).findIdx? (· == 0) with
  | some k => exact ⟨pool.extract i (i+k),by simp [StringPool.lookup,StringPool.scan,h]⟩
  | none =>
    have zero : 0 ∈ pool.data.toList.drop i := List.mem_iff_getElem?.mpr
      ⟨pool.size-1-i,by simpa [List.getElem?_drop,show i+(pool.size-1-i) = pool.size-1 by omega] using (show pool.data[pool.size-1]? = some 0 from nul)⟩
    simpa using (List.findIdx?_eq_none_iff.mp h) 0 zero


private theorem endCell {a : Area} (nonempty : a.len ≠ 0)
    (last : ((Area.mk (a.stop-1) 1).bytes src)[0]? = some 0) :
    (a.bytes src).size = a.len ∧ (a.bytes src)[(a.bytes src).size-1]? = some 0 := by
  obtain ⟨room,zero⟩ := getElem?_eq_some_iff.mp last
  simp only [Area.bytes,Area.stop,ByteArray.size_extract] at room
  have bound : a.pos+a.len ≤ src.size := by omega
  have sz : (a.bytes src).size = a.len := by simp [Area.bytes,Area.stop,ByteArray.size_extract,Nat.min_eq_left bound]
  refine ⟨sz,?_⟩
  rw [sz,getElem?_pos _ _ (by omega)]
  simp only [Area.bytes,Area.stop,ByteArray.getElem_extract,Nat.add_zero] at zero ⊢
  simpa only [show a.pos+(a.len-1) = a.pos+a.len-1 by omega] using congrArg some zero

private theorem outside (pool : ByteArray) (h : pool.size ≤ i) :
    StringPool.lookup pool i = .error "invalid string-table reference" := by
  simp [StringPool.lookup,StringPool.scan,List.drop_eq_nil_of_le (by simpa using h : pool.data.toList.length ≤ i)]

private instance : LawfulMonad Query := LawfulMonad.mk' Query
  (by intro α x; induction x with
      | done => rfl
      | bytes a k ih => change Query.bytes a _ = Query.bytes a k; congr; funext b; exact ih b)
  (by intros; rfl)
  (by intro α β γ x f g; induction x with
      | done => rfl
      | bytes a k ih => change Query.bytes a _ = Query.bytes a _; congr; funext b; exact ih b)

private abbrev eval (src : ByteArray) (x : Reading α) := x.run.run src

private theorem runBind (q : Query α) (k : α → Query β) (src : ByteArray) :
    (q >>= k).run src = (k (q.run src)).run src := by
  induction q with
  | done => rfl
  | bytes a rest ih => exact ih _

@[local simp] private theorem evBind (x : Reading α) (k : α → Reading β) (src : ByteArray) :
    eval src (x >>= k) = eval src x >>= fun x => eval src (k x) := by
  simp only [eval,ExceptT.run_bind,runBind]
  cases x.run.run src <;> rfl

@[local simp] private theorem evPure (x : α) : eval src (pure x) = .ok x := rfl
@[local simp] private theorem evFetch (a : Area) : eval src (fetch a) = .ok (a.bytes src) := rfl
@[local simp] private theorem evLift (x : Except String α) : eval src (liftExcept x) = x := by cases x <;> rfl
@[local simp] private theorem evThrow (e : String) : eval src (throw e : Reading α) = .error e := rfl

@[local simp] private theorem okBind (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
@[local simp] private theorem errBind (e : String) (k : α → Except String β) : (Except.error e >>= k) = .error e := rfl
@[local simp] private theorem evMap (f : α → β) (x : Reading α) : eval src (f <$> x) = f <$> eval src x := by
  change eval src (x >>= fun a => pure (f a)) = _
  rw [evBind]
  cases eval src x <;> rfl

@[local simp] private theorem okMap (f : α → β) (x : α) : (f <$> (Except.ok x : Except String α)) = .ok (f x) := rfl

theorem election (src head : ByteArray) (ss : Array Entry) (name missing : String) :
    eval src (LinkedOwners.label head ss name missing) = (do
      let t ← Section.stringTable head ss
      Section.Scope.lookup (ss,t.file.bytes src) name.toUTF8 (fun _ => missing)) := by
  cases ht : Section.stringTable head ss with
  | error e => simp only [LinkedOwners.label,ht,evBind,evLift,errBind]
  | ok t =>
    simp only [LinkedOwners.label,ht,evBind,evLift,okBind]
    by_cases empty : t.file.len = 0
    · simp [empty]
    · simp only [beq_iff_eq,ite_eq_right empty,evBind,evMap,evFetch,okMap,okBind]
      split
      · simp
      · rename_i strict
        simp only [Bool.or_eq_true,bne_iff_ne,Array.contains_iff_mem,not_or] at strict
        obtain ⟨sz,zero⟩ := endCell empty (by simpa using strict.1)
        simp only [Section.Scope.lookup,Section.Scope.lookup?,Subarray.forIn_eq_forIn_toList]
        generalize (ss.toSubarray 1).toList = work
        induction work with
        | nil => simp; rfl
        | cons x xs ih =>
          simp only [List.forIn_cons,evBind]
          by_cases good : x.nameIndex < t.file.len
          · obtain ⟨actual,read⟩ := total (i := x.nameIndex) (by simpa [sz] using good) zero
            have hit : actual = name.toUTF8 ↔ x.nameIndex+(name.toUTF8.push 0).size ≤ t.file.len ∧
                (Area.mk (t.file.pos+x.nameIndex) (name.toUTF8.push 0).size).bytes src = name.toUTF8.push 0 := by
              simpa [Indirect.spelling,read,Except.toOption] using (match_iff (a := t.file) (src := src) (i := x.nameIndex) strict.2)
            by_cases fits : x.nameIndex+(name.toUTF8.push 0).size ≤ t.file.len
            · by_cases eq : (Area.mk (t.file.pos+x.nameIndex) (name.toUTF8.push 0).size).bytes src = name.toUTF8.push 0
              · have same := hit.mpr ⟨fits,eq⟩
                simp only [ByteArray.size_push,String.size_toByteArray,String.toUTF8_eq_toByteArray] at fits eq same
                simp [good,fits,eq,read,same,evBind,evFetch,evPure,okBind]; rfl
              · have diff : actual ≠ name.toUTF8 := fun h => eq (hit.mp h).2
                simp only [ByteArray.size_push,String.size_toByteArray,String.toUTF8_eq_toByteArray] at fits eq diff
                simpa [good,fits,eq,read,diff,evBind,evFetch,evPure,okBind] using ih
            · have diff : actual ≠ name.toUTF8 := fun h => fits (hit.mp h).1
              simp only [ByteArray.size_push,String.size_toByteArray,String.toUTF8_eq_toByteArray] at fits diff
              simpa [good,fits,read,diff,evBind,evPure,okBind] using ih
          · have err := outside (t.file.bytes src) (by omega : (t.file.bytes src).size ≤ x.nameIndex)
            simp [good,err,evThrow,errBind]

/-- The short first name cannot match, the next name does, and a later invalid
    index must not be visited. The empty table takes the old error path. -/
private def traceControl (len : Nat) : List (Nat × Nat) × Option Nat :=
  let entry := fun kind pos size idx => (⟨0,kind,⟨pos,size⟩,0,0,0,1,idx⟩ : Entry)
  let head := (ByteArray.mk (Array.replicate 64 0)).set! 50 1
  let file := head ++ ".ok".toUTF8.push 0
  let ss := #[entry 0 0 0 0,entry 3 64 len 3,entry 1 0 0 0,entry 1 0 0 99]
  let q := (LinkedOwners.label head ss ".ok").run
  ((q.spans file).map (fun a => (a.pos,a.len)),(q.run file).toOption.map (·.kind))

#guard traceControl 4 == ([(67,1),(64,4)],some 1)
#guard traceControl 0 == ([(64,0)],none)

end ElfTheory.LabelElection
