import Erasure
open Patchelf.Elf ClassView StoredNeeded MappedPathSet Independent
namespace Patchelf.Elf.ClassView.MappedPathSet
def priorSlot (src : ByteArray) (area : Span) (index : Nat) (old text : ByteArray) : Except String (VersionSlot src) := do
  let some s ← pathNameSource src | throw "unsupported versioned path source"
  need (supported s true && index > 0) "uninterpreted versioned path consumer"
  let roles ← pools src s
  need (!roles.isEmpty && roles.all (fun (r,p) => p == area && r.pool[index-1]? == some 0 &&
    (r.rows.filter (fun row => pathTag row.1)).map Prod.snd == #[index] &&
    (StringTable.mk r.pool).lookup index == some old)) "versioned path coordinates differ"
  let span := Span.mk (area.pos+index) (old.size+1)
  let resources ← versionResources src s
  let mut reads := (← prepare src s 29 false).reads ++ resources ++ (← objectProtectionAt src s (.ok [span]))
  for r in s.linked do reads := r.extent :: reads
  for (_,rs) in s.worlds do
    for r in rs do reads := (← s.view.runtimeOrigin (some r.layers) src r.extent.pos r.extent.len) :: reads
  for (r,_) in roles do
    for name in roleNames s r false do
      if name.size ≤ old.size && old.extract (old.size-name.size) old.size == name then
        reads := ⟨span.pos+old.size-name.size,name.size+1⟩ :: reads
  need (reads.all (fun r => r.within src.size)) "versioned read exceeds source"
  let required := reads.filter (·.overlaps span)
  let before := span.bytes src
  -- Preserve the tail from the first observable byte that clearing would change.
  -- Bytes inside the requested spelling and terminator must still satisfy every read.
  let stop := if text.size ≤ old.size then Id.run do
    for i in [text.size+1:old.size] do
      let pos := span.pos+i
      if before[i]? != some 88 && required.any (fun r => r.pos ≤ pos && pos < r.pos+r.len) then
        return i
    return old.size
    else old.size
  let patch := rewritePathRange before 0 stop text
  let tags := roles.flatMap fun (r,_) => (r.rows.filter (fun row => pathTag row.1)).toList.map Prod.fst
  if h : StoredNeeded.Licensed src [(span,patch)] required then
    return ⟨stop,span,patch,required,tags.eraseDups,h⟩
  throw "versioned spelling shares changed bytes"
private theorem fbind {x : Except String α} {y : Except String β} (p : α → β)
    (a : p <$> x = y) (f : γ → δ) (g : α → Except String γ) (h : β → Except String δ)
    (step : ∀ v, f <$> g v = h (p v)) :
    f <$> (x >>= g) = (y >>= h) := by
  subst y; cases x with
  | error => rfl
  | ok v => exact step v

private theorem sameBind (x : Except String α) {f : γ → δ}
    (g : α → Except String γ) (h : α → Except String δ)
    (s : ∀ v, f <$> g v = h v) :
    f <$> (x >>= g) = (x >>= h) := by
  cases x with
  | error => rfl
  | ok v => exact s v

private theorem eraseMarked (x : Except String α) : Subtype.val <$> marked x = x := by cases x <;> rfl

private def stepMap (p : α → β) : ForInStep α → ForInStep β
  | .done x => .done (p x)
  | .yield x => .yield (p x)
private theorem walk (xs : List γ) (p : α → β) (a : α)
    (f : γ → α → Except String (ForInStep α)) (g : γ → β → Except String (ForInStep β))
    (step : ∀ x y, stepMap p <$> f x y = g x (p y)) :
    p <$> forIn xs a f = forIn xs (p a) g := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply fbind (stepMap p) (step x a) _ _ _
    intro st
    cases st with
    | done => rfl
    | yield v => exact ih v

private theorem run_eq (x : Id α) (f g : α → Id β) (h : ∀ a, f a = g a) :
    (x >>= f).run = (x >>= g).run := h x
private theorem mk_eq {src : ByteArray} {n m : Nat} {sp : Span} {b t : ByteArray}
    {reads : List Span} {tags : List Nat}
    {l : Licensed src [(sp,b)] reads} {r : Licensed src [(sp,t)] reads}
    (ns : n = m) (bs : b = t) :
    (⟨n,sp,b,reads,tags,l⟩ : VersionSlot src) = ⟨m,sp,t,reads,tags,r⟩ := by
  cases ns; cases bs; rfl
theorem compare (src : ByteArray) (area : Span) (index : Nat) (old text : ByteArray) :
    versionSlot src area index old text = priorSlot src area index old text := by
  unfold versionSlot versionSlotFrom priorSlot
  apply fbind Subtype.val (eraseMarked _) _ _ _
  rintro ⟨v,h⟩
  cases v with
  | none => rfl
  | some s =>
    apply sameBind; intro _
    apply sameBind; intro roles
    apply sameBind; intro _
    apply fbind Subtype.val (eraseMarked _) _ _ _
    rintro ⟨resources, h⟩
    apply sameBind; intro plan
    apply sameBind; intro objects
    refine fbind Subtype.val ?_ _ _ _ ?_
    · rw [←Array.forIn_toList,←Array.forIn_toList]
      apply walk
      intros; rfl
    intro a
    refine fbind Subtype.val ?_ _ _ _ ?_
    · apply walk
      rintro ⟨page,rows⟩ x
      refine fbind Subtype.val ?_ _ _ _ ?_
      · apply walk
        intro r y
        apply sameBind; intro extent; rfl
      · intro st; rfl
    intro b
    refine fbind Subtype.val ?_ _ _ _ ?_
    · apply walk
      rintro ⟨r,pool⟩ x
      refine fbind Subtype.val ?_ _ _ _ ?_
      · apply walk
        intro name y
        dsimp only
        split <;> rfl
      · intro st; rfl
    intro c
    apply sameBind; intro _
    let span := Span.mk (area.pos+index) (old.size+1)
    let required := c.val.filter (·.overlaps span)
    let before := span.bytes src
    let pred := fun i => before[i]? != some 88 &&
      required.any fun r => r.pos ≤ span.pos+i && span.pos+i < r.pos+r.len
    extract_lets rq bytes cj dep patch tags err rq0 oj orig patch0 tags0 err0
    have d : dep = checkedCap text.size old.size pred := by
      dsimp only [dep,checkedCap,pred,before,required,span,bytes,rq]
      split
      · with_reducible apply run_eq
        intro z
        cases z.fst <;> rfl
      · rfl
    have o : orig = if text.size ≤ old.size then beforeCap (text.size+1) old.size pred else old.size := by
      dsimp only [orig,beforeCap,pred,before,required,span,bytes,rq0]
      split
      · with_reducible apply run_eq
        intro z
        cases z.fst <;> rfl
      · rfl
    have stop : dep.val = orig := by rw [d,o,cap_eq]
    have pair : patch = patch0 := by dsimp only [patch,patch0]; rw [stop]
    by_cases ok : Licensed src [(span,patch)] rq
    · have keep : Licensed src [(span,patch0)] rq0 := pair ▸ ok
      dsimp only [span] at ok keep
      simp only [dif_pos ok,dif_pos keep]
      exact congrArg Except.ok (mk_eq stop pair)
    · have deny : ¬ Licensed src [(span,patch0)] rq0 := pair ▸ ok
      dsimp only [span] at ok deny
      simp only [dif_neg ok,dif_neg deny]
      rfl
#print axioms compare
end Patchelf.Elf.ClassView.MappedPathSet
