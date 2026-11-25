import Editor.FirstRunpath
import Init.Data.Range.Lemmas
import Init.Data.List.Find
open Editor Header Dynamic CallbackSource

namespace FirstChoice
structure Domain where
  range : Std.Legacy.Range
  atGap : Nat → Except String Resource
  original : View
  base : View
  ps : Array Entry
  worlds : List Nat
  ranges : List Area

def Domain.run (d : Domain) : Except String Resource := do
  for gap in d.range do
    if let .ok r := d.atGap gap then
      let plan := r.writes.foldl View.write d.base
      if let .ok (_,fresh) := Section.rows plan true then
        if d.worlds.all (fun q => keepsInitial d.original plan d.ps fresh q d.ranges) then return r
  throw "no same-page prefix retains the enrolled reads"

def Domain.offer (d : Domain) (gap : Nat) : Option Resource :=
  match d.atGap gap with
  | .ok r =>
    let plan := r.writes.foldl View.write d.base
    match Section.rows plan true with
    | .ok (_,fresh) => if d.worlds.all (fun q => keepsInitial d.original plan d.ps fresh q d.ranges) then some r else none
    | .error _ => none
  | .error _ => none

def Domain.gaps (d : Domain) := List.range' d.range.start d.range.size d.range.step

def failMessage := "no same-page prefix retains the enrolled reads"

theorem first (d : Domain) :
    d.run = (d.gaps.findSome? d.offer).elim (.error failMessage) .ok := by
  unfold Domain.run Domain.gaps
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' d.range.start d.range.size d.range.step = gaps
  induction gaps with
  | nil => rfl
  | cons a tail ih =>
    rw [List.forIn_cons,List.findSome?_cons]
    cases h : d.atGap a with
    | error err =>
      have e : d.offer a = none := by simp only [Domain.offer,h]
      rw [e]; exact ih
    | ok r =>
      dsimp only
      cases q : Section.rows (r.writes.foldl View.write d.base) true with
      | error err =>
        have e : d.offer a = none := by simp only [Domain.offer,h,q]
        rw [e]; exact ih
      | ok pair =>
        rcases pair with ⟨_,fresh⟩
        dsimp only
        cases k : d.worlds.all (fun page => keepsInitial d.original (r.writes.foldl View.write d.base) d.ps fresh page d.ranges)
        · have e : d.offer a = none := by simp only [Domain.offer,h,q,k,Bool.false_eq_true,ite_false]
          rw [e]; exact ih
        · have e : d.offer a = some r := by simp only [Domain.offer,h,q,k,ite_true]
          rw [e]; rfl

structure Attempts where
  head : Except String Domain
  separate : Option (Unit → Except String Domain)

def Attempts.run (s : Attempts) : Except String Resource :=
  let primary := s.head >>= Domain.run
  match s.separate with
  | none => primary
  | some next => match primary with
    | .ok r => .ok r
    | .error _ => next () >>= Domain.run

end FirstChoice
