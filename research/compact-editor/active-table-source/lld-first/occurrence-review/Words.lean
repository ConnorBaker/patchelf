import Editor.Versions
import FileReading
import Std.Data.HashMap.Lemmas

namespace VersionOccurrence
abbrev Site := Bool × Nat
abbrev Value := Editor.Versions.Named Nat
abbrev Memo := Std.HashMap Nat Nat

/-- Ordered logical output and the field offsets actually decoded, in first-use order. -/
def once (field : Nat → Except String Nat) : List Site → Memo → Except String (List Value × List Nat)
  | [], _ => pure ([], [])
  | (role, k) :: rest, seen => do
    if let some v := seen[k]? then
      let (vs, reads) ← once field rest seen
      return ((role, k, v) :: vs, reads)
    let v ← field k
    let (vs, reads) ← once field rest (seen.insert k v)
    return ((role, k, v) :: vs, k :: reads)

abbrev Sound (field : Nat → Except String Nat) (seen : Memo) :=
  ∀ k v, seen[k]? = some v → field k = .ok v

def one (field : Nat → Except String Nat) (s : Site) : Except String Value :=
  (fun v => (s.1,s.2,v)) <$> field s.2

theorem ordered (field : Nat → Except String Nat) (sites : List Site) (seen : Memo)
    (correct : Sound field seen) :
    Prod.fst <$> once field sites seen = sites.mapM (one field) := by
  induction sites generalizing seen with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨role,k⟩
    rw [List.mapM_cons]
    cases h : seen[k]? with
    | some v =>
      rw [← ih seen correct]
      have read := correct k v h
      cases hr : once field rest seen <;>
        simp only [once,h,one,read,Bind.bind,Except.bind,Pure.pure,Except.pure,
          Functor.map,Except.map,hr]
    | none =>
      cases read : field k with
      | error e => simp only [once,h,one,read,Bind.bind,Except.bind,Functor.map,Except.map]
      | ok v =>
        have ins : Sound field (seen.insert k v) := by
          intro j x hit
          by_cases eq : k = j
          · subst j
            have eq' : v = x := by simpa using hit
            exact eq' ▸ read
          · exact correct j x (by simpa [Std.HashMap.getElem?_insert,eq] using hit)
        rw [← ih _ ins]
        cases hr : once field rest (seen.insert k v) <;>
          simp only [once,h,one,read,Bind.bind,Except.bind,Pure.pure,Except.pure,
            Functor.map,Except.map,hr]

/-- Physical word positions in their order of first logical use. -/
def firstUses (known : Nat → Bool) : List Site → List Nat
  | [] => []
  | s :: ss =>
    if known s.2 then firstUses known ss
    else s.2 :: firstUses (fun j => s.2 == j || known j) ss

theorem physical (field : Nat → Except String Nat) (sites : List Site) (seen : Memo)
    (result : once field sites seen = .ok (rows,reads)) : reads = firstUses seen.contains sites := by
  induction sites generalizing seen rows reads with
  | nil => cases result; rfl
  | cons s rest ih =>
    rcases s with ⟨role,k⟩
    cases h : seen[k]? with
    | some v =>
      have known : seen.contains k = true := by simp [Std.HashMap.contains_eq_isSome_getElem?,h]
      simp only [firstUses,known,ite_true]
      cases hr : once field rest seen with
      | error e => simp [once,h,hr,Bind.bind,Except.bind] at result
      | ok r =>
        rcases r with ⟨vs,rs⟩
        simp [once,h,hr,Bind.bind,Except.bind,Pure.pure,Except.pure] at result
        exact result.2 ▸ ih seen hr
    | none =>
      have missing : seen.contains k = false := by simp [Std.HashMap.contains_eq_isSome_getElem?,h]
      simp only [firstUses,missing,Bool.false_eq_true,ite_false]
      cases r : field k with
      | error e => simp [once,h,r,Bind.bind,Except.bind] at result
      | ok v =>
        cases hr : once field rest (seen.insert k v) with
        | error e => simp [once,h,r,hr,Bind.bind,Except.bind] at result
        | ok p =>
          rcases p with ⟨vs,rs⟩
          have eq := ih _ hr
          simp [once,h,r,hr,Bind.bind,Except.bind,Pure.pure,Except.pure] at result
          obtain ⟨_,rfl⟩ := result
          rw [show (seen.insert k v).contains = (fun j => k == j || seen.contains j) from
            funext fun _ => Std.HashMap.contains_insert] at eq
          exact congrArg (k :: ·) eq

open Editor Acquisition FileReading

private theorem evalMap (b : ByteArray) (g : α → Reading β) (ss : List α) :
    eval b (ss.mapM g) = ss.mapM (fun s => eval b (g s)) := by
  have loop (xs : List α) (acc : List β) :
      eval b (List.mapM.loop g xs acc) = List.mapM.loop (fun s => eval b (g s)) xs acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mapM.loop,evalBind]
      cases eval b (g x) with
      | error e => rfl
      | ok y => exact ih _
  exact loop ss []

/-- Bind the cache comparison to the field reads selected by the actual editor. -/
theorem wordQueryOnSites (b : ByteArray) (f : Header.Format) (p size n : Nat) (d : Bool)
    (elected : eval b (Versions.sites f b.size p size n d) = .ok ss) :
    eval b (Versions.wordQuery f b.size p size n d) =
      Prod.fst <$> once (fun k => eval b (field f k 4)) (ss.map (fun s => (s.1,s.2.1))) ∅ := by
  rw [ordered _ _ _ (by intro k v h; simp at h)]
  simp only [Versions.wordQuery,evalBind,elected,okBind,evalMap,List.mapM_map]
  congr 1

end VersionOccurrence
