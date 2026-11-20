import Snapshot
import Init.Data.Range.Lemmas
import Init.Data.Array.Monadic
namespace VerdefAdequacy
open Patchelf.Elf ClassView
private abbrev Partial (f : α → Option β) (g : γ → Option δ)
    (a : α → Except String γ) (b : β → Except String δ) :=
  ∀ x, (a x).toOption.bind g = (f x).bind (fun y => (b y).toOption)

private theorem bindOption (v : Except String α) (k : α → Except String β) :
    (v >>= k).toOption = v.toOption.bind (fun x => (k x).toOption) := by cases v <;> rfl

private theorem seq (first : Partial f g a b) (second : Partial g h c d) :
    Partial f h (fun x => a x >>= c) (fun y => b y >>= d) := by
  intro x
  simp only [bindOption,Option.bind_assoc]
  calc
    _ = (a x).toOption.bind (fun z => (g z).bind (fun y => (d y).toOption)) := by simp only [second]
    _ = _ := by simp only [← Option.bind_assoc,first]

private def liftStep (f : α → Option β) : ForInStep α → Option (ForInStep β)
  | .done x => (f x).map ForInStep.done
  | .yield x => (f x).map ForInStep.yield

private theorem ranged (f : α → Option β) (a : Nat → α → Except String (ForInStep α))
    (b : Nat → β → Except String (ForInStep β))
    (step : ∀ i, Partial f (liftStep f) (a i) (b i)) (n : Nat) :
    Partial f f (fun s => forIn [:n] s a) (fun s => forIn [:n] s b) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  suffices ∀ (l : List Nat), Partial f f (fun s => forIn l s a) (fun s => forIn l s b) from this _
  intro l
  induction l with
  | nil =>
    intro s
    cases e : f s <;> simp [List.forIn_nil,e,Pure.pure,Except.pure,Except.toOption]
  | cons i l ih =>
    simp only [List.forIn_cons]
    apply seq (step i)
    intro x
    cases x with
    | done z => cases e : f z <;> simp [liftStep,e,Pure.pure,Except.pure,Except.toOption]
    | yield z => simpa [liftStep,Option.bind_map] using ih z

private abbrev Names := Array (Nat × ByteArray)
private def resolve (p : StringTable) (ks : Array Nat) : Option Names :=
  (ks.mapM (definitionName p) : Except String Names).toOption
private def state (p : StringTable) (x : MProd Nat (Array Nat)) : Option (MProd Nat Names) :=
  (resolve p x.snd).map (MProd.mk x.fst)
private theorem resolve_push (p : StringTable) (ks : Array Nat) (k : Nat) :
    resolve p (ks.push k) = (resolve p ks).bind (fun ns => (p.lookup k).map (fun b => ns.push (k,b))) := by
  rw [show ks.push k = ks ++ #[k] from rfl]
  simp only [resolve,Array.mapM_append]
  cases a : (ks.mapM (definitionName p) : Except String Names) with
  | error => rfl
  | ok ns =>
    cases b : p.lookup k <;> simp [definitionName,b,Array.mapM_eq_mapM_toList,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Functor.map,Except.map,Except.toOption]

private theorem guardSame (op : Except String Unit) (r : Option α) (f : β → Option γ)
    (l : Unit → Except String β) (k : α → Unit → Except String γ)
    (h : (l ()).toOption.bind f = r.bind (fun x => (k x ()).toOption)) :
    (op >>= l).toOption.bind f = r.bind (fun x => (op >>= k x).toOption) := by
  cases op with
  | error e => cases r <;> rfl
  | ok u => cases u; exact h

private theorem rangeBind (f : α → Option β) (a : Nat → α → Except String (ForInStep α))
    (b : Nat → β → Except String (ForInStep β)) (n : Nat) (x : α)
    (c : α → Except String γ) (d : β → Except String δ) (h : γ → Option δ)
    (step : ∀ i, Partial f (liftStep f) (a i) (b i)) (finish : Partial f h c d) :
    ((forIn [:n] x a) >>= c).toOption.bind h =
      (f x).bind (fun y => ((forIn [:n] y b) >>= d).toOption) :=
  seq (ranged f a b step n) finish x

private theorem okBind (k : α → Except String β) (x : α) : (Except.ok x >>= k) = k x := rfl
private theorem rangeKnown (f : α → Option β) (a : Nat → α → Except String (ForInStep α))
    (b : Nat → β → Except String (ForInStep β)) (n : Nat) (x : α) (y : β)
    (c : α → Except String γ) (d : β → Except String δ) (h : γ → Option δ)
    (known : f x = some y) (step : ∀ i, Partial f (liftStep f) (a i) (b i)) (finish : Partial f h c d) :
    ((forIn [:n] x a) >>= c).toOption.bind h = ((forIn [:n] y b) >>= d).toOption := by
  simpa only [known,Option.bind_some] using rangeBind f a b n x c d h step finish

private theorem rangePos (p : StringTable) (pos n : Nat) (ks : Array Nat)
    (a : Nat → MProd Nat (Array Nat) → Except String (ForInStep (MProd Nat (Array Nat))))
    (b : Nat → MProd Nat Names → Except String (ForInStep (MProd Nat Names)))
    (c : MProd Nat (Array Nat) → Except String γ) (d : MProd Nat Names → Except String δ)
    (h : γ → Option δ)
    (step : ∀ i, Partial (state p) (liftStep (state p)) (a i) (b i))
    (finish : Partial (state p) h c d) :
    ((forIn [:n] ⟨pos,ks⟩ a) >>= c).toOption.bind h =
      (resolve p ks).bind (fun names => ((forIn [:n] ⟨pos,names⟩ b) >>= d).toOption) := by
  simpa only [state,Option.bind_map] using rangeBind (state p) a b n ⟨pos,ks⟩ c d h step finish

theorem names_agree (f : Format) (bytes : ByteArray) (count : Nat) (p : StringTable) :
    (definitionNames f bytes count p).toOption = (originalNames f bytes count p).toOption := by
  unfold definitionNames
  rw [bindOption]
  change (definitionOffsets f bytes count).toOption.bind (resolve p) = _
  unfold definitionOffsets originalNames
  cases guard : need (decide (count > 0) && decide (count ≤ bytes.size/20)) "invalid VERDEF count" with
  | error => rfl
  | ok u =>
    cases u
    simp only [okBind]
    apply rangeKnown (f := state p)
    · simp [state,resolve,Array.mapM_eq_mapM_toList,Except.toOption,Pure.pure,Except.pure,Functor.map,Except.map]
    · intro i x
      rcases x with ⟨pos,ks⟩
      simp only [state,Option.bind_map]
      apply guardSame
      apply guardSame
      apply guardSame
      dsimp only
      let stop := if i+1 == count then bytes.size else pos+f.read bytes (pos+16) 4
      let n := f.read bytes (pos+6) 2
      let oldStep (j : Nat) (r : MProd Nat Names) : Except String (ForInStep (MProd Nat Names)) := do
        need (r.fst+8 ≤ stop) "truncated Verdaux"
        let k := f.read bytes r.fst 4
        let some name := p.lookup k | throw "invalid Verdaux name"
        let delta := f.read bytes (r.fst+4) 4
        need (if j+1 == n then delta == 0 else delta ≥ 8 && delta%4 == 0) "invalid Verdaux next link"
        return .yield ⟨r.fst+delta,r.snd.push (k,name)⟩
      apply rangePos (b := oldStep) (p := p) (n := f.read bytes (pos+6) 2) (pos := pos + f.read bytes (pos+12) 4) (ks := ks) (h := liftStep (state p)) (d := fun r => pure (ForInStep.yield ⟨if (i+1 == count) then bytes.size else pos+f.read bytes (pos+16) 4,r.snd⟩))
      · rintro j ⟨aux,offsets⟩
        simp only [state,Option.bind_map]
        dsimp only [oldStep]
        apply guardSame
        let k := f.read bytes aux 4
        let delta := f.read bytes (aux+4) 4
        generalize next : need (if j+1 == n then delta == 0 else delta ≥ 8 && delta%4 == 0) "invalid Verdaux next link" = res
        cases q : resolve p offsets <;> cases hit : p.lookup k <;> cases res <;>
          simp [state,liftStep,k,delta,n] at next hit ⊢ <;>
          simp [Functor.map,Except.map,next,hit,q,Except.toOption,liftStep,state,resolve_push]
      · rintro ⟨aux,offsets⟩
        cases q : resolve p offsets <;> simp [state,liftStep,q,Pure.pure,Except.pure,Bind.bind,Except.bind,Except.toOption]
    · rintro ⟨pos,ks⟩
      cases q : resolve p ks <;> simp [state,q,Except.toOption,Pure.pure,Except.pure]
private theorem bindCongr (m : Option α) {f g : α → Option β} (h : ∀ x, f x = g x) : m.bind f = m.bind g := by
  cases m <;> simp [h]

theorem selected_agree (v : View) (bs : ByteArray) :
    (v.versionDefinitions bs).toOption = (originalSelected v bs).toOption := by
  unfold View.versionDefinitions View.definitionArea originalSelected
  simp only [bind_assoc,DefinitionArea.denote]
  simp only [bindOption]
  repeat' (apply bindCongr; intro)
  split <;> simp_all only [bindOption,Option.bind_assoc,names_agree] <;>
    repeat' (apply bindCongr; intro)
  all_goals rfl
theorem read_agree (bytes : ByteArray) :
    (readVersionDefinitions bytes).toOption = (originalRead bytes).toOption := by
  unfold readVersionDefinitions originalRead
  simp only [bindOption,selected_agree]

theorem read_success (bytes : ByteArray) (seen : VersionDefinitions) :
    readVersionDefinitions bytes = .ok seen ↔ originalRead bytes = .ok seen := by
  have h := read_agree bytes
  cases a : readVersionDefinitions bytes <;> cases b : originalRead bytes <;>
    simp_all [Except.toOption]
end VerdefAdequacy
