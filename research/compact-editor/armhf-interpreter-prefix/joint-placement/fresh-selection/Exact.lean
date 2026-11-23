import Publication
open Editor Header Interpreter

namespace WindowFile
def inPlace (src path : ByteArray) (s : Site) (ps : Table) :=
  let q := s.entry
  (ps.2.find? fun l => l.kind == 1 && l.info &&& 4 != 0 && l.va ≤ q.va &&
    q.va+(path.size+1) ≤ l.va+l.file.len && l.file.pos+(q.va-l.va) == q.file.pos).isSome &&
  (src.extract q.file.stop (q.file.pos+(path.size+1))).data.all (· == 0)

def tailAt (src path : ByteArray) (s : Site) (ps : Table) (r : Room) (stay : Bool) (l : Entry) :=
  let q := s.entry
  let minimum := if stay then 0 else
    l.file.pos+(Header.firstFree r.support.ranges (l.va+l.extent) q.alignment (path.size+1)-l.va)
  Header.readableTail? src ps.2 s.table.2 r.metadata q l (path.size+1) stay minimum

def noEarlier (src path : ByteArray) (s : Site) (ps : Table) (r : Room) :=
  !inPlace src path s ps && ps.2.all fun l =>
    (tailAt src path s ps r true l).isNone && (tailAt src path s ps r false l).isNone

private theorem forList (xs : List α) (b : β) (f : α → β → E (ForInStep β))
    (h : ∀ a ∈ xs, f a b = .ok (.yield b)) : forIn xs b f = .ok b := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.forIn_cons,h a (.head _)]
    exact ih (fun x hx => h x (.tail _ hx))
private theorem forArray (xs : Array α) (b : β) (f : α → β → E (ForInStep β))
    (h : ∀ a ∈ xs, f a b = .ok (.yield b)) : forIn xs b f = .ok b := by
  rw [←Array.forIn_toList]; apply forList; simpa using h

theorem choose_last {src path s ps p r} (fallback : Unit → Interpreter.E {b // Interpreter.Reads b path})
    (early : noEarlier src path s ps r = true) :
    choose src path s ps p r fallback = fallback () := by
  simp only [noEarlier,Bool.and_eq_true,Bool.not_eq_true',Array.all_eq_true] at early
  obtain ⟨pad,tail⟩ := early
  have ht (st : Bool) (l : Entry) (h : l ∈ ps.2) : tailAt src path s ps r st l = none := by
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp h
    have hs := tail i hi
    cases st
    · simpa using hs.2
    · simpa using hs.1
  unfold tailAt at ht
  unfold inPlace at pad
  unfold choose
  dsimp only
  split <;> simp_all only [Option.isSome_some,Bool.true_and,pure_bind,ite_false,Bool.false_eq_true]
  all_goals simp only [List.forIn_cons,List.forIn_nil,bind,Except.bind,pure,Except.pure]
  all_goals rw [forArray]
  all_goals try (solve | intro l h; have H := ht true l h; simp at H; simp [H])
  all_goals try dsimp only
  all_goals try rw [forArray]
  all_goals try (solve | intro l h; have H := ht false l h; simp at H; simp [H])
  all_goals try rfl

theorem Offered.exact {src path page} (g : Offered src path page)
    (earlier : noEarlier src path g.s g.ps g.r = true) :
    Interpreter.set src path page = .ok (emit src (g.ws++g.after)) := by
  have result : resize src path g.s g.ps g.p page =
      .ok ⟨emit src (g.ws++g.after),g.reads⟩ := by
    simp only [resize,g.resources,bind,Except.bind]
    rw [choose_last _ earlier]
    exact fresh_eq g.plan g.reads
  simp [Interpreter.set,g.selected,g.programs,g.first,g.width,result,bind,Except.bind,pure,Except.pure]
