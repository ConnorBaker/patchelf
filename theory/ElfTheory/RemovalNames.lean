import ElfTheory.NeededRead
import ElfTheory.DynamicRows
import ElfTheory.Spelling

namespace ElfTheory.Removal
open Editor Editor.Header Editor.Dynamic
abbrev Row := WordRow

structure Roots where
  f : Format
  machine : Nat
  programs : Array Entry
  sections : Array Entry
  runtime : Option Entry
  named : Entry
  strings : Option Area
  linked : Area
  pages : List Nat
  contained : runtime.all (fun r => named.file.pos == r.file.pos && named.file.len ≤ r.file.len)


def key (rs : List WordRow) := (NeededRead.values rs 5, NeededRead.values rs 10)

def roleNames (tag : Nat) (tables : List ByteArray) (rs : List WordRow) :=
  tables.mapM fun t => (NeededRead.values rs tag).mapM (Indirect.spelling t)

abbrev names := roleNames 1

private def vote (unwanted : List ByteArray) (index : Nat) (table : ByteArray) : Option Bool := do
  return !unwanted.contains (← Indirect.spelling table index)

def keep (tables unwanted : List ByteArray) (r : WordRow) : Option Bool := do
  if r.1 != 1 then return true
  let t :: ts := tables | none
  let b ← vote unwanted r.2 t
  if ts.all (fun p => vote unwanted r.2 p == some b) then return b else none

abbrev filteredLines (ns : List (List ByteArray)) (unwanted : List ByteArray) :=
  ns.map (·.filter fun s => !unwanted.contains s)

/-- A modifier belongs to its immediate successor, including the terminal row. -/
def tagged (rs : List WordRow) : List (WordRow × Option Nat) :=
  (rs.zip (none :: rs.map (fun r => if r.1 == 0x6ffffdfd then some r.2 else none))).filter (·.1.1 != 0x6ffffdfd)

def markedNames (ts : List ByteArray) (rs : List WordRow) :=
  let edges := (tagged rs).filter fun (r,_) => [1,0x7ffffffd,0x7fffffff].contains r.1
  ts.map fun t => edges.map fun (r,flag) => (r.1,flag,Indirect.spelling t r.2)

def otherRows (paths : Bool) (rs : List WordRow) :=
  ((tagged rs).filter fun (r,_) => r.1 != 1 && !(paths && (r.1 == 15 || r.1 == 29))).map fun (r,flag) =>
    (r.1,if r.1 == 0 || r.1 == 0x6ffffffe then 0 else r.2,flag)

def compact (old : List WordRow) (votes : List (Option WordRow)) :=
  ((old.zip votes).zip (votes.tail ++ [some (0,0)])).filterMap fun ((r,keep),next) =>
    if r.1 == 0x6ffffdfd && next.isNone then none else keep

def redirect (to : Option Nat) (r : WordRow) :=
  if r.1 == 0x6ffffffe then (r.1,to.getD r.2) else r

private theorem mapM_cons_some {f : α → Option β} {x xs ys}
    (h : (x :: xs).mapM f = some ys) : ∃ y, f x = some y ∧ ∃ zs, xs.mapM f = some zs ∧ y::zs = ys := by
  simpa only [List.mapM_cons,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] using h

theorem mapM_image {f : α → Option β} {g : α → Option γ} {op : β → γ} {xs : List α} {ys : List β}
    (source : xs.mapM f = some ys) (point : ∀ x ∈ xs, ∀ y, f x = some y → g x = some (op y)) :
    xs.mapM g = some (ys.map op) := by
  induction xs generalizing ys with
  | nil => simp at source; subst ys; rfl
  | cons x xs ih =>
    obtain ⟨y,read,zs,rest,rfl⟩ := mapM_cons_some source
    simp [point x (by simp) y read,ih rest (fun a m => point a (by simp [m]))]

end ElfTheory.Removal

namespace ElfTheory.Addition
open Editor Editor.Header
private def encoded (name : ByteArray) : Option ByteArray :=
  if 0 ∈ name.data then none else some (name.push 0)

private def hasSpelling (t : ByteArray) (wire : Option ByteArray) (i : Nat) :=
  wire.any fun bytes => t.extract i (i+bytes.size) == bytes

private theorem matches_iff : hasSpelling t (encoded n) i ↔ Indirect.spelling t i = some n := by
  rw [Spelling.table_iff]
  by_cases h : 0 ∈ n.data <;> simp [hasSpelling,encoded,h]

/-- Which representations of this resident operand respect its original subscribers? -/
def wordFits (src : ByteArray) (held : List Area) (f : Format) (pos i : Nat) :=
  i < f.limit && pos+f.width ≤ src.size && preserves src held [f.putWord pos 0 i]

def resident? (src : ByteArray) (held : List Area) (f : Format) (pos : Nat) (tables : List ByteArray) (want : ByteArray → ByteArray)
    (incoming : List (ByteArray × ByteArray) := []) :=
  let limit := (tables.headD .empty).size
  let views := (tables.map fun t => (t,encoded (want t))) ++ incoming.map fun (t,name) => (t,encoded name)
  ((f.read src pos f.width).toOption.toList ++ List.range limit).find? fun i =>
    i < limit && views.all (fun (t,wire) => hasSpelling t wire i) && wordFits src held f pos i

theorem resident_resources : (resident? src held f pos tables want extra).isSome ↔
    ∃ i < (tables.headD .empty).size, (∀ t ∈ tables, Indirect.spelling t i = some (want t)) ∧
      (∀ d ∈ extra, Indirect.spelling d.1 i = some d.2) ∧ wordFits src held f pos i := by
  simp only [resident?,List.find?_isSome,List.mem_append,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,List.all_append,List.all_map,Function.comp_apply,List.all_eq_true,matches_iff]
  grind

theorem resident_iff : (resident? src held f pos tables want).isSome ↔
    ∃ i < (tables.headD .empty).size, (∀ t ∈ tables, Indirect.spelling t i = some (want t)) ∧ wordFits src held f pos i := by
  simpa using (resident_resources (extra := []) (src := src) (held := held) (f := f) (pos := pos) (tables := tables) (want := want))

theorem resident_satisfies (hit : resident? src held f pos ts want extra = some i) :
    (∀ t ∈ ts, Indirect.spelling t i = some (want t)) ∧
    (∀ d ∈ extra, Indirect.spelling d.1 i = some d.2) ∧ wordFits src held f pos i := by
  have ok := List.find?_some hit
  simp only [Bool.and_eq_true,List.all_append,List.all_map,Function.comp_apply,List.all_eq_true,matches_iff] at ok
  exact ⟨ok.1.2.1,ok.1.2.2,ok.2⟩

theorem resident_reads (hit : resident? src held f pos ts want extra = some i) :
    ∀ t ∈ ts, Indirect.spelling t i = some (want t) := (resident_satisfies hit).1

end ElfTheory.Addition
