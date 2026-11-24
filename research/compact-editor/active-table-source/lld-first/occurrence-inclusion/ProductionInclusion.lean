import Editor.Versions
import Production
import Init.Data.List.Sort.Lemmas
import Init.Data.Range.Lemmas
open Acquisition Editor.Header Editor.Versions

namespace ProductionLaw
private abbrev Row (α : Type) := Area × Option (Named α)
private inductive Packed : Nat → Nat → List (Row α) → Prop
  | nil (bound : a ≤ b) : Packed a b []
  | cons (start : a ≤ x.1.pos) (width : 8 ≤ x.1.len) (tail : Packed x.1.stop b xs) :
      Packed a b (x :: xs)

private theorem Packed.lower (p : Packed a b xs) (bound : a' ≤ a) : Packed a' b xs := by
  cases p with
  | nil h => exact .nil (Nat.le_trans bound h)
  | cons h w tail => exact .cons (Nat.le_trans bound h) w tail

private theorem Packed.join (p : Packed a b xs) (q : Packed b c ys) : Packed a c (xs ++ ys) := by
  induction p with
  | nil h => exact q.lower h
  | cons h w _ ih => exact .cons h w (ih q)

private theorem Packed.capacity (p : Packed a b xs) : a+8*xs.length ≤ b := by
  induction p with
  | nil => simpa
  | cons h w tail ih => simp only [Area.stop] at ih; simp only [List.length_cons]; omega

private theorem Packed.member (p : Packed a b xs) (m : x ∈ xs) : a ≤ x.1.pos := by
  induction p with
  | nil => contradiction
  | cons h w tail ih =>
    cases List.mem_cons.mp m with
    | inl eq => cases eq; exact h
    | inr rest => have := ih rest; simp only [Area.stop] at this; omega

private theorem Packed.sorted {xs : List (Row α)} (p : Packed a b xs) :
    xs.Pairwise (fun x y => decide (x.1.pos ≤ y.1.pos) = true) := by
  induction p with
  | nil => exact .nil
  | cons h w tail ih =>
    exact .cons (fun x m => by have := tail.member m; simp only [Area.stop] at this; simp; omega) ih

private theorem Packed.neighbors {aux : Row α → Bool} {d : Bool} {xs : List (Row α)} (p : Packed a b xs) :
    (xs.zip xs.tail).all (fun (x,y) => x.1.stop ≤ y.1.pos || (d && aux x && aux y && x.1.pos == y.1.pos)) := by
  induction p with
  | nil => rfl
  | @cons lo x hi tail h w sub ih =>
    cases tail with
    | nil => rfl
    | cons y ys =>
      have le := sub.member (List.mem_cons_self ..)
      simpa [le] using ih

private inductive Rel (R : α → β → Prop) : Query (Except String α) → Query (Except String β) → Prop
  | fail : Rel R (.done (.error e)) q
  | ok : R a b → Rel R (.done (.ok a)) (.done (.ok b))
  | bytes : (∀ b, Rel R (p b) (q b)) → Rel R (.bytes s p) (.bytes s q)

private abbrev Agrees (R : α → β → Prop) (x : Reading α) (y : Reading β) := Rel R x.run y.run

private theorem reflQ (p : Query (Except String α)) : Rel Eq p p := by
  induction p with
  | done e => cases e with | ok _ => exact .ok rfl | error => exact .fail
  | bytes _ _ ih => exact .bytes ih

private theorem bind {x : Reading α} {y : Reading β} (h : Agrees R x y)
    {f : α → Reading γ} {g : β → Reading δ} (c : ∀ a b, R a b → Agrees S (f a) (g b)) :
    Agrees S (x >>= f) (y >>= g) := by
  change Rel R x.run y.run at h
  change Rel S (x.run.bind _) (y.run.bind _)
  generalize hx : x.run = p at h ⊢
  generalize hy : y.run = q at h ⊢
  clear hx hy
  induction h with
  | fail => exact .fail
  | ok h => exact c _ _ h
  | bytes _ ih => exact .bytes ih

private theorem bindRight {x : Reading α} {y : Reading β} (h : Agrees R x y) {g : β → Reading δ}
    (c : ∀ a b, R a b → Agrees S (pure a) (g b)) : Agrees S x (y >>= g) := by
  change Rel R x.run y.run at h
  change Rel S x.run (y.run.bind _)
  generalize hx : x.run = p at h ⊢
  generalize hy : y.run = q at h ⊢
  clear hx hy
  induction h with
  | fail => exact .fail
  | ok h => exact c _ _ h
  | bytes _ ih => exact .bytes ih

private theorem common (p : Reading α) {f : α → Reading γ} {g : α → Reading δ}
    (h : ∀ a, Agrees R (f a) (g a)) : Agrees R (p >>= f) (p >>= g) :=
  bind (reflQ _) (fun a _ eq => eq ▸ h a)

private theorem oldChain : @Production.chain = fun {α} f start stop count width visit =>
    @chain α f start stop count width visit none := rfl

private abbrev Acc (α : Type) := Nat × Array α
private def step (f : Format) (stop count width : Nat) (visit : Nat → Nat → Reading (List α)) (cap : Option Nat)
    (i : Nat) (a : Acc α) : Reading (ForInStep (Acc α)) := do
  if a.1 % 4 != 0 || a.1 + width > stop then throw "invalid version record extent"
  let delta ← field f (a.1+width-4) 4
  let limit := if delta == 0 then stop else a.1+delta
  unless (delta == 0) == (i+1 == count) && a.1+width ≤ limit && limit ≤ stop do throw "invalid version record link"
  let refs := a.2 ++ (← visit a.1 limit).toArray
  if cap.any (refs.size > ·) then throw "overlapping version records"
  return .yield (limit,refs)

private theorem expanded (f : Format) (start stop count width : Nat) (visit : Nat → Nat → Reading (List α)) (cap : Option Nat) :
    chain f start stop count width visit cap =
    (if count == 0 || start+count*width > stop then throw "invalid version record count" else do
      let a ← forIn [:count] (start,#[]) (step f stop count width visit cap)
      pure a.2.toList) := by
  unfold chain; split <;> rfl

private def State {α} (lo stop count i : Nat) (a : Acc (Named α)) (b : Acc (Row α)) : Prop :=
  a.1 ≤ stop ∧ (i < count → a.1 = b.1) ∧ Packed lo a.1 b.2.toList ∧ a.2.toList = b.2.toList.filterMap Prod.snd

private inductive Yield (R : α → β → Prop) : ForInStep α → ForInStep β → Prop
  | next : R a b → Yield R (.yield a) (.yield b)

private theorem iterate (f : Nat → α → Reading (ForInStep α)) (g : Nat → β → Reading (ForInStep β))
    (R : Nat → α → β → Prop) (i n : Nat) (a : α) (b : β) (h : R i a b)
    (step_ok : ∀ j a b, i ≤ j → j < i+n → R j a b → Agrees (Yield (R (j+1))) (f j a) (g j b)) :
    Agrees (R (i+n)) (forIn (List.range' i n) a f) (forIn (List.range' i n) b g) := by
  induction n generalizing i a b with
  | zero => exact .ok h
  | succ n ih =>
    simp only [List.range'_succ,List.forIn_cons]
    apply bind (step_ok _ _ _ (by omega) (by omega) h)
    intro old new both
    cases both with
    | next ok =>
      rw [show i+(n+1) = (i+1)+n by omega]
      exact ih _ _ _ ok (fun j a b lo hi inv => step_ok j a b (by omega) (by omega) inv)


private theorem nextRow {α} (f : Format) (lo stop top count width : Nat) (cap : Option Nat)
    (left : Nat → Nat → Reading (List (Named α))) (right : Nat → Reading (List (Row α)))
    (larger : stop ≤ top) (budget : ∀ c ∈ cap, (stop-lo)/8 ≤ c)
    (visits : ∀ pos lim, lo ≤ pos → pos+width ≤ lim → lim ≤ stop →
      Agrees (fun xs ys => Packed pos lim ys ∧ xs = ys.filterMap Prod.snd) (left pos lim) (right pos))
    (i : Nat) (a : Acc (Named α)) (b : Acc (Row α)) (within : i < count)
    (st : State lo stop count i a b) :
    Agrees (Yield (State lo stop count (i+1))) (step f stop count width left none i a)
      (step f top count width (fun p _ => right p) cap i b) := by
  obtain ⟨pos,old⟩ := a
  obtain ⟨pos',acc⟩ := b
  obtain ⟨hb,sync,packed,project⟩ := st
  simp only at hb sync packed project
  obtain rfl := sync within
  unfold step
  dsimp only
  by_cases invalid : (pos % 4 != 0 || decide (pos+width > stop)) = true
  · simp only [invalid,ite_true]; exact .fail
  have pass : (pos % 4 != 0 || decide (pos+width > top)) = false := by
    simp at invalid ⊢; omega
  simp only [invalid,pass,ite_false,Bool.false_eq_true]
  apply common
  intro delta
  let e := if delta == 0 then stop else pos+delta
  let n := if delta == 0 then top else pos+delta
  by_cases linked : ((delta == 0) == (i+1 == count) && decide (pos+width ≤ e) && decide (e ≤ stop)) = true
  · have facts := linked
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at facts
    have beyond : e ≤ n := by dsimp [e,n]; split <;> omega
    have nt : n ≤ top := by by_cases zero : delta = 0 <;> simp [e,n,zero] at facts ⊢ <;> omega
    have nl : ((delta == 0) == (i+1 == count) && decide (pos+width ≤ n) && decide (n ≤ top)) = true := by
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]; exact ⟨⟨facts.1.1,by omega⟩,nt⟩
    change Agrees _ (if _ then _ else _) (if _ then _ else _)
    rw [ite_eq_left linked,ite_eq_left nl]
    have bp := packed.capacity
    apply bind (visits pos e (by omega) facts.1.2 facts.2)
    intro xs ys result
    obtain ⟨valid,values⟩ := result
    have joined := packed.join valid
    have enough : cap.any (fun k => decide ((acc ++ ys.toArray).size > k)) = false := by
      cases cap with
      | none => rfl
      | some cap =>
        have bound := budget cap (by simp)
        have used := joined.capacity
        simp only [List.length_append,Array.length_toList] at used
        simp; omega
    simp only [Option.any_none,Bool.false_eq_true,ite_false,enough]
    apply Rel.ok; apply Yield.next
    refine ⟨facts.2,?_,?_,?_⟩
    · intro live
      by_cases zero : delta = 0 <;> simp [e,zero] at facts ⊢ <;> omega
    · simpa [e] using joined
    · simp [project,values]
  · change Agrees _ (if _ then _ else _) _
    rw [ite_eq_right linked]
    exact .fail


private theorem chain_match {α} (f : Format) (start stop top count width : Nat) (cap : Option Nat)
    (old : Nat → Nat → Reading (List (Named α))) (new : Nat → Reading (List (Row α)))
    (larger : stop ≤ top) (budget : ∀ c ∈ cap, (stop-start)/8 ≤ c)
    (visits : ∀ pos lim, start ≤ pos → pos+width ≤ lim → lim ≤ stop →
      Agrees (fun xs ys => Packed pos lim ys ∧ xs = ys.filterMap Prod.snd) (old pos lim) (new pos)) :
    Agrees (fun xs ys => Packed start stop ys ∧ xs = ys.filterMap Prod.snd)
      (Production.chain f start stop count width old) (chain f start top count width (fun p _ => new p) cap) := by
  rw [oldChain]
  simp only [expanded]
  by_cases bad : (count == 0 || decide (start+count*width > stop)) = true
  · simp only [bad,ite_true]; exact .fail
  have good : (count == 0 || decide (start+count*width > top)) = false := by
    simp at bad ⊢; omega
  simp only [bad,good,ite_false,Bool.false_eq_true]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have valid : start ≤ stop := by simp at bad; omega
  have beginState : @State α start stop count 0 (start,#[]) (start,#[]) :=
    ⟨valid,fun _ => rfl,.nil (Nat.le_refl _),rfl⟩
  have loop := iterate (step f stop count width old none) (step f top count width (fun p _ => new p) cap)
    (State start stop count) 0 count _ _ beginState
    (fun i a b _ h s => nextRow f start stop top count width cap old new larger budget visits i a b
      (by simpa using h) s)
  rw [show ([:count] : Std.Legacy.Range).size = count by simp [Std.Legacy.Range.size]]
  apply bind loop
  intro a b final
  obtain ⟨atEnd,_,packet,values⟩ := final
  exact .ok ⟨by simpa using packet.join (.nil atEnd),values⟩


private theorem nodes (nameAt : Nat → Reading α) (f : Format) (fileSize pos size count : Nat) (d : Bool) :
    Agrees Eq (Production.layout nameAt f fileSize pos size count d) (layout nameAt f fileSize pos size count d) := by
  unfold Production.layout layout
  by_cases eof : pos + size > fileSize <;> simp only [eof,ite_false,ite_true]
  · exact .fail
  let head := if d then 20 else 16
  let width := if d then 8 else 16
  have budget : ∀ c ∈ (if d then none else some (size / 8)), (pos+size-pos)/8 ≤ c := by cases d <;> simp
  apply bindRight (chain_match f pos (pos+size) (pos+size) count head _ _ _ (Nat.le_refl _) budget ?_)
  · intro xs ys cells
    obtain ⟨packed,projection⟩ := cells
    have ordered := List.mergeSort_of_pairwise packed.sorted
    rw [ordered]
    have neighbors := packed.neighbors (d := d) (aux := fun r => r.2.any (fun v => !v.1))
    rw [ite_eq_left neighbors]
    exact .ok projection
  · intro base limit baseLow fits inFile
    apply common
    intro revision
    split
    · apply common
      intro n
      apply common
      intro aux
      by_cases away : aux < (if d then 20 else 16)
      · simp only [away,ite_true]; exact .fail
      · simp only [away,ite_false]
        have offset : head ≤ aux := Nat.le_of_not_gt away
        apply bind (chain_match f (base+aux) limit (pos+size) n width none _ _ inFile (by simp) ?_)
        · intro xs ys cells
          obtain ⟨packed,projection⟩ := cells
          have gap : Packed (base+head) limit ys := packed.lower (by omega)
          have header : 8 ≤ head := by dsimp [head]; split <;> decide
          cases d
          · apply common
            intro file
            exact .ok ⟨.cons (Nat.le_refl _) header gap, by simp [projection]⟩
          · exact .ok ⟨.cons (Nat.le_refl _) header gap,by simpa using projection⟩
        · intro a e lo inside _
          apply common
          intro value
          apply Rel.ok
          refine ⟨.cons (Nat.le_refl _) ?_ (.nil inside),rfl⟩
          dsimp [width]; split <;> decide
    · exact .fail


private theorem query (f : Format) (fileSize pos size count : Nat) (d : Bool) :
    Agrees Eq (Production.wordQuery f fileSize pos size count d) (wordQuery f fileSize pos size count d) :=
  bind (nodes _ _ _ _ _ _ _) (fun _ _ eq => eq ▸ reflQ _)

private theorem response {x y : Query (Except String α)} (h : Rel Eq x y) (v : View)
    (ok : x.run v = .ok out) : y.run v = .ok out := by
  induction h with
  | fail => contradiction
  | ok eq => cases eq; exact ok
  | bytes _ ih => exact ih _ ok

private theorem ranges {x y : Query (Except String α)} (h : Rel Eq x y) (b : ByteArray)
    (ok : x.run b = .ok out) : y.spans b = x.spans b := by
  induction h with
  | fail => contradiction
  | ok => rfl
  | bytes _ ih => exact congrArg (_ :: ·) (ih _ ok)

theorem layout_preserved (nameAt : Nat → Reading α) (f : Format) (fileSize pos size count : Nat)
    (d : Bool) (v : View) (ok : (Production.layout nameAt f fileSize pos size count d).run.run v = .ok out) :
    (layout nameAt f fileSize pos size count d).run.run v = .ok out :=
  response (nodes ..) _ ok

theorem queryPreserved (f : Format) (fileSize pos size count : Nat) (d : Bool) (b : ByteArray)
    (ok : (Production.wordQuery f fileSize pos size count d).run.run b = .ok out) :
    (wordQuery f fileSize pos size count d).run.run b = .ok out ∧
    (wordQuery f fileSize pos size count d).run.spans b = (Production.wordQuery f fileSize pos size count d).run.spans b :=
  ⟨response (query ..) _ ok,ranges (query ..) _ ok⟩

end ProductionLaw
#print axioms ProductionLaw.queryPreserved
