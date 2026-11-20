import PoolRecords
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
namespace VersionSupport.PoolRecords
set_option maxRecDepth 4096
abbrev Entry := DemandEntry
abbrev Acc := MProd (Option (List Entry)) (MProd (List Entry) Nat)
def parent (a : Image) (va : Nat) : Except String (Entry × Nat) := do
  let f := a.view.format
  need (va%4 == 0 && va+16 ≤ 256^f.word) "invalid mapped VERNEED address"
  let raw ← a.read va 16
  let code := f.read raw 4 4
  let some name := a.pool.lookup code | throw "invalid mapped VERNEED provider"
  let off := f.read raw 8 4
  let (rev,count) ← descriptor f (raw.extract 0 4) off a.bytes.size
  let (aux,rs) ← a.aux (va+off) count
  return (⟨va,code,name,(rev,aux),⟨va,16⟩::rs⟩, f.read raw 12 4)

def nextOK (n : Nat) := need (n ≥ 16 && n%4 == 0) "invalid mapped VERNEED next link"

def parents (a : Image) : Nat → Nat → Except String (List Entry)
  | 0,_ => throw "unterminated mapped VERNEED chain"
  | n+1,va => do
    let (entry,next) ← parent a va
    if next == 0 then return [entry]
    nextOK next
    return entry :: (← parents a n (va+next))

private def advance (a : Image) (_ : Nat) (s : Acc) : Except String (ForInStep Acc) := do
  let (entry,next) ← parent a s.snd.snd
  let pending := entry :: s.snd.fst
  if next == 0 then return .done ⟨some pending.reverse,pending,s.snd.snd⟩
  nextOK next
  return .yield ⟨none,pending,s.snd.snd+next⟩

private def finish (s : Acc) : Except String (List Entry) :=
  match s.fst with | some es => pure es | none => throw "unterminated mapped VERNEED chain"

private theorem walk (a : Image) (n i va : Nat) (pending : List Entry) :
    (forIn (List.range' i n) (⟨none,pending,va⟩ : Acc) (advance a) >>= finish) =
    (fun xs => pending.reverse ++ xs) <$> parents a n va := by
  induction n generalizing i va pending with
  | zero => rfl
  | succ k ih =>
    simp only [List.range'_succ,List.forIn_cons,advance,parents]
    cases hp : parent a va with
    | error => rfl
    | ok r =>
      obtain ⟨e,next⟩ := r
      dsimp only [bind,Except.bind]
      by_cases stop : next == 0
      · simp [stop,finish,pure,Except.pure,Functor.map,Except.map]
      · simp only [stop,Bool.false_eq_true,if_false]
        cases good : nextOK next with
        | error => rfl
        | ok _ =>
          change (forIn (List.range' (i+1) k) (⟨none,e::pending,va+next⟩ : Acc) (advance a) >>= finish) = _
          rw [ih]
          cases tail : parents a k (va+next) <;> simp [Functor.map,Except.map,pure,Except.pure]

theorem parent_fold (a : Image) (va : Nat) :
    readDemandChain a.view a.bytes a.pages a.pool va = parents a (a.bytes.size/16+1) va := by
  have h := walk a (a.bytes.size/16+1) 0 va []
  simp at h
  change _ = _
  rw [← h]
  simp only [readDemandChain,Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.div_one]
  congr 1
  · apply congrArg (fun g => forIn _ _ g)
    funext i s
    unfold advance parent Image.read Image.aux nextOK
    simp only [bind,Except.bind,pure,Except.pure]
    repeat' (first | rfl | split <;> try simp_all only)
  · funext s
    rcases s with ⟨done,pending,va⟩
    cases done <;> rfl
end VersionSupport.PoolRecords
#print axioms VersionSupport.PoolRecords.parent_fold
