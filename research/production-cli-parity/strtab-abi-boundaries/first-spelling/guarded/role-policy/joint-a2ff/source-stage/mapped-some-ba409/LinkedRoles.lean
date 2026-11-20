import Row
open Patchelf.Elf Patchelf.Elf.ClassView
namespace ChangedRole

abbrev Names := MProd (Array PathNameRole) DeclaredSymbolNames
def takeSection (f : Format) (v : View) (b : ByteArray) (st : Names) (s : ClassView.Section) :
    Except String Names := do
  let ⟨linked,symbols⟩ := st
  if !(s.kind == 11 || s.kind == 6) then return st
  let some pool := v.sections[s.link]? | throw "missing linked string table"
  need (s.file.within b.size && pool.file.within b.size) "name source outside file"
  let bytes := pool.file.bytes b
  if s.kind == 11 then return ⟨linked,symbols.push (← StoredRunpath.names f (s.file.bytes b) bytes)⟩
  let rows ← f.rows b ⟨s.file.pos,s.file.len/f.dynamic.size*f.dynamic.size⟩
  return ⟨linked.push ⟨s.file,0,[],rows,bytes,#[],← pathRoleStrings bytes rows⟩,symbols⟩

private theorem foldToFor (a : Array α) (start stop : β) (f : β → α → Except String β)
    (g : α → β → Except String (ForInStep β))
    (same : ∀ i x, g i x = ForInStep.yield <$> f x i)
    (ok : a.toList.foldlM f start = .ok stop) : forIn a start g = .ok stop := by
  have gEq : g = fun i x => ForInStep.yield <$> f x i := by funext i x; exact same i x
  rw [gEq,←Array.forIn_toList]
  generalize a.toList = xs at ok ⊢
  induction xs generalizing start with
  | nil => exact ok
  | cons i is ih =>
    cases first : f start i with
    | error why => simp [List.foldlM_cons,first,Bind.bind,Except.bind] at ok
    | ok next =>
      simp only [List.foldlM_cons,first,Bind.bind,Except.bind] at ok
      simp only [List.forIn_cons,first,Functor.map,Except.map,Bind.bind,Except.bind]
      exact ih next ok

theorem static_read (b : ByteArray) (f : Format) (v : View) (ns : Names)
    (format : identify (b.extract 0 16) = .ok f)
    (arch : f.wide = true ∧ f.msb = false ∧ f.header.size ≤ b.size ∧
      f.field b f.header 0 .machine = 183 ∧ f.field b f.header 0 .kind = 3)
    (obtained : view b = .ok v) (absent : v.segments.any (·.kind == 2) = false)
    (sections : v.sections.toList.foldlM (takeSection f v b) ⟨#[],#[]⟩ = .ok ns) :
    pathNameSource b = .ok (some ⟨v,ns.2,ns.1,[]⟩) := by
  unfold pathNameSource
  simp only [format,arch.1,arch.2.1,arch.2.2.2.1,arch.2.2.2.2,obtained,absent,
    Bool.not_false,Bool.true_and,Bool.not_true,bne_self_eq_false,
    Bool.false_or,decide_eq_false (Nat.not_lt_of_ge arch.2.2.1),Bool.false_eq_true,if_false,
    Except.bind,Bind.bind,Except.pure,Pure.pure]
  rw [foldToFor v.sections _ ns _ _ ?_ sections]
  intro s st
  rcases st with ⟨l,n⟩
  simp only [takeSection,Functor.map,Except.map,Bind.bind,Except.bind,Pure.pure,Except.pure]
  cases good : (s.kind == 11 || s.kind == 6) <;> simp
  cases pick : v.sections[s.link]? with
  | none => rfl
  | some p =>
    simp only
    cases bound : need (s.file.within b.size && p.file.within b.size) "name source outside file" with
    | error e => rfl
    | ok u =>
      simp only
      by_cases sym : s.kind ≠ 11
      · cases rows : f.rows b ⟨s.file.pos,s.file.len/f.dynamic.size*f.dynamic.size⟩ with
        | error e => simp [sym]
        | ok rs => cases h : pathRoleStrings (p.file.bytes b) rs <;> simp [sym,h]
      · have yes : s.kind = 11 := Classical.not_not.mp sym
        cases h : StoredRunpath.names f (s.file.bytes b) (p.file.bytes b) <;> simp [yes]
end ChangedRole
