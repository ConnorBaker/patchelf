import JointRead

namespace Patchelf.Research.JointWatch
open Elf Elf.ClassView Elf.StoredNeeded MappedPathSet Apps

abbrev Checked (src : ByteArray) (qs : Request) (before : Reading) (s : PathNameSource)
    (text : ByteArray) (force : Bool) :=
  {r : Apps.Result qs before s text force // check src s text force r.bytes = .ok r.bytes}

private theorem accept_checked {src qs before s text force candidate r}
    (h : Apps.accept src qs before s text force candidate = .ok r) :
    check src s text force r.bytes = .ok r.bytes := by
  unfold Apps.accept at h
  split at h <;> rename_i eq
  · contradiction
  · split at h
    · contradiction
    · split at h
      · cases h
        simpa only [(checked_meaning eq).1] using eq
      · contradiction

private def acceptChecked (src qs before s text force) (candidate : ByteArray) :
    Except String (Checked src qs before s text force) := do
  let ⟨r,h⟩ ← marked (Apps.accept src qs before s text force candidate)
  return ⟨r,accept_checked h⟩

private def finish (src qs before s text force) (candidate : ByteArray) :
    Except String (Checked src qs before s text force) := do
  let o ← elected candidate qs
  let out := (cleanup src s candidate (o.flatMap Prod.snd)).toOption.getD candidate
  acceptChecked src qs before s text force out

def preferred (src qs before s text force) (ordinary : Unit → Except String ByteArray) :=
  acceptChecked src qs before s text force src <|>
    (ordinary () >>= finish src qs before s text force)

def certified (hr : readWatch src qs = .ok before) (hp : Resources src s qs text force p os count) :
    Checked src qs before s text force :=
  let law := result hp
  ⟨⟨emit src p.words,law.2.1.trans hr,(checked_meaning law.1).2⟩,law.1⟩

def choose (src qs before s text force) (ordinary : Unit → Except String ByteArray)
    (hs : pathNameSource src = .ok (some s)) (hr : readWatch src qs = .ok before) :
    Except String (Checked src qs before s text force) :=
  match preferred src qs before s text force ordinary with
  | .ok r => .ok r
  | .error _ =>
    match qualify src s hs qs text force with
    | .ok q => .ok (certified hr q.property)
    | .error _ =>
      (MappedPathSet.stored src s (if force then 15 else 29) text >>= finish src qs before s text force)
        <|> (shortened src s text force >>= finish src qs before s text force)

theorem choose_certified (hp : preferred src qs before s text force ordinary = .error msg)
    (hq : qualify src s hs qs text force = .ok q) (hr : readWatch src qs = .ok before) :
    choose src qs before s text force ordinary hs hr = .ok (certified hr q.property) := by
  simp [choose,hp,hq]

def set (src : ByteArray) (qs : Request) (text : ByteArray) (force : Bool)
    (ordinary : Unit → Except String ByteArray) : Except String ByteArray := do
  need (!text.data.contains 0) "counted text with embedded NUL requires a separate storage contract"
  let ⟨os,hs⟩ ← marked (pathNameSource src)
  let some s := os | throw "expected AArch64 ET_DYN path source"
  let ⟨before,hr⟩ ← marked (readWatch src qs)
  return (← choose src qs before s text force ordinary hs hr).val.bytes

private theorem mark_ok (h : a = .ok x) : marked a = .ok ⟨x,h⟩ := by cases h; rfl

private theorem set_eq (noNul : text.data.contains 0 = false)
    (hs : pathNameSource src = .ok (some s)) (hr : readWatch src qs = .ok before)
    (ordinary : Unit → Except String ByteArray) :
    set src qs text force ordinary =
      (fun r => r.val.bytes) <$> choose src qs before s text force ordinary hs hr := by
  have hn : (0 : UInt8) ∉ text.data := by simpa using noNul
  cases c : choose src qs before s text force ordinary hs hr <;>
    simp [set,need,hn,mark_ok hs,mark_ok hr,c,bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

private theorem from_bind {a : Except String α} {f : α → Except String β}
    (ok : (a >>= f) = .ok b) : ∃ x, a = .ok x ∧ f x = .ok b := by
  cases a with
  | error _ => contradiction
  | ok x => exact ⟨x,rfl,ok⟩

theorem set_sound (done_ : set src qs text force ordinary = .ok bytes) :
    ∃ s before, ∃ r : Checked src qs before s text force,
      pathNameSource src = .ok (some s) ∧ readWatch src qs = .ok before ∧ r.val.bytes = bytes := by
  unfold set at done_
  obtain ⟨_,_,step⟩ := from_bind done_
  obtain ⟨⟨os,hs⟩,_,step⟩ := from_bind step
  cases os with
  | none => exact nomatch step
  | some s =>
    obtain ⟨⟨before,hr⟩,_,step⟩ := from_bind step
    obtain ⟨r,_,out⟩ := from_bind step
    exact ⟨s,before,r,hs,hr,Except.ok.inj out⟩

theorem set_useful (noNul : text.data.contains 0 = false)
    (hs : pathNameSource src = .ok (some s)) (hr : readWatch src qs = .ok before)
    (hq : qualify src s hs qs text force = .ok q) (ordinary : Unit → Except String ByteArray) :
    ∃ r : Checked src qs before s text force, set src qs text force ordinary = .ok r.val.bytes := by
  obtain ⟨r,chosen⟩ : ∃ r, choose src qs before s text force ordinary hs hr = .ok r := by
    cases hb : preferred src qs before s text force ordinary with
    | ok r => exact ⟨r,by simp [choose,hb]⟩
    | error e => exact ⟨_,choose_certified hb hq hr⟩
  exact ⟨r,by simp [set_eq noNul hs hr,chosen,Functor.map,Except.map]⟩
end Patchelf.Research.JointWatch
