import SliceSearch
import SliceName

namespace SliceRoles
open Editor.Header ElfTheory NeededRead SliceSearch SliceName IntervalAssignments
abbrev Code := Writes

private theorem digits_size (i w : Nat) : (digits i w).length = w := by
  induction w generalizing i <;> simp_all [digits]

private def pair (r : Ref) (i : Nat) (n : ByteArray) : Code :=
  [(r.word.pos,(digits i r.word.len).toByteArray),(r.pool.pos+i,n.push 0)]

private def options (r : Ref) (n : ByteArray) : List Code :=
  (List.range r.pool.len).filterMap fun i =>
    if i < 256^r.word.len ∧ i+n.size < r.pool.len ∧ 0 ∉ n.data then some (pair r i n) else none

private def prefer (src : ByteArray) (ws : List Code) : List Code :=
  let (same,others) := ws.partition fun code => code.all fun w => (site w).bytes src == w.2
  same ++ others

private theorem mem_prefer : ∀ {a : Code}, a ∈ prefer src ws ↔ a ∈ ws := by
  intro a; unfold prefer; rw [List.mem_append,← List.mem_partition]

private theorem mem_options : a ∈ options r n ↔ ∃ i < 256^r.word.len,
    i+n.size < r.pool.len ∧ 0 ∉ n.data ∧ a = pair r i n := by
  simp only [options,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨i,_,ok⟩
    split at ok
    · rename_i h
      exact ⟨i,h.1,h.2.1,h.2.2,(Option.some.inj ok).symm⟩
    · contradiction
  · rintro ⟨i,small,room,clean,rfl⟩
    exact ⟨i,by omega, by simp [small,room,clean]⟩

private theorem read_pair : Reads out (pair r i n) ↔
    r.word.bytes out = (digits i r.word.len).toByteArray ∧
    out.extract (r.pool.pos+i) (r.pool.pos+i+(n.size+1)) = n.push 0 := by
  simp only [Reads,pair,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,site]
  simp [Area.bytes,Area.stop,digits_size]

private def group (src : ByteArray) (r : Ref) (change : Ref → ByteArray → ByteArray) : List Code :=
  match r.name src with
  | none => []
  | some original => prefer src (options r (change r original))

private theorem group_reads (limit : r.word.stop ≤ out.size) : (∃ ws ∈ group src r change, Reads out ws) ↔
    ∃ x, r.name src = some x ∧ r.name out = some (change r x) := by
  cases original : r.name src with
  | none => simp [group,original]
  | some x =>
    simp only [group,original,mem_prefer,mem_options,Option.some.injEq,exists_eq_left']
    rw [SliceName.indexed out _ r limit]
    constructor
    · rintro ⟨_,⟨i,small,room,clean,rfl⟩,s⟩
      obtain ⟨word,str⟩ := read_pair.mp s
      exact ⟨i,small,clean,room,word,str⟩
    · rintro ⟨i,small,clean,room,word,str⟩
      exact ⟨_,⟨i,small,room,clean,rfl⟩,read_pair.mpr ⟨word,str⟩⟩

private theorem limits (inb : r.InBounds src.size) (a : Code) (ha : a ∈ group src r change) : ∀ w ∈ a, (site w).stop ≤ src.size := by
  cases original : r.name src with
  | none => simp_all [group]
  | some x =>
    simp only [group,original,mem_prefer,mem_options] at *
    obtain ⟨i,_,room,_,rfl⟩ := ‹∃ _, _›
    obtain ⟨word,pool⟩ := inb
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,site]
    simp only [Area.stop,List.size_toByteArray,digits_size,ByteArray.size_push] at *
    omega

def solve (src : ByteArray) (held : List Area) (refs : List Ref) (change : Ref → ByteArray → ByteArray) :=
  SliceSearch.solve src held (refs.map (group src · change))

theorem source_iff (src : ByteArray) (held : List Area) (refs : List Ref) (change : Ref → ByteArray → ByteArray)
    (bounded : ∀ r ∈ refs, r.InBounds src.size) (keep : ∀ a ∈ held, a.stop ≤ src.size) :
    (solve src held refs change).isSome ↔ ∃ out : ByteArray, out.size = src.size ∧
      (∀ r ∈ refs, ∃ x, r.name src = some x ∧ r.name out = some (change r x)) ∧
      ∀ a ∈ held, a.bytes out = a.bytes src := by
  rw [solve,SliceSearch.source_iff]
  · apply exists_congr
    intro out
    apply and_congr_right
    intro sz
    apply and_congr_left
    intro _
    simp only [List.forall_mem_map]
    apply forall_congr'
    intro r
    apply forall_congr'
    intro m
    exact group_reads (sz ▸ (bounded r m).1)
  · simpa only [List.forall_mem_map] using fun r hr a ha => limits (bounded r hr) a ha
  · exact keep

theorem winner (src : ByteArray) (held : List Area) (refs : List Ref) (change : Ref → ByteArray → ByteArray)
    (bounded : ∀ r ∈ refs, r.InBounds src.size) (win : solve src held refs change = some out) :
    out.size = src.size ∧ (∀ r ∈ refs, ∃ x, r.name src = some x ∧ r.name out = some (change r x)) ∧
      ∀ a ∈ held, a.bytes out = a.bytes src := by
  obtain ⟨size,groups,keep⟩ := SliceSearch.winner _ _ _ win
  exact ⟨size,fun r m => (group_reads (size ▸ (bounded r m).1)).mp (groups _ (List.mem_map_of_mem m)),keep⟩

def Source (src : ByteArray) (held : List Area) (refs : List Ref) (change : Ref → ByteArray → ByteArray) : Prop :=
  ∃ ws ∈ SliceSearch.choices (refs.map (group src · change)) [], IntervalAssignments.feasible src ws held

theorem from_source (src : ByteArray) (held : List Area) (refs : List Ref) (change : Ref → ByteArray → ByteArray)
    (bounded : ∀ r ∈ refs, r.InBounds src.size) (capacity : Source src held refs change) :
    ∃ out, solve src held refs change = some out ∧ out.size = src.size ∧
      (∀ r ∈ refs, ∃ x, r.name src = some x ∧ r.name out = some (change r x)) ∧
      ∀ a ∈ held, a.bytes out = a.bytes src := by
  obtain ⟨out,win⟩ := Option.isSome_iff_exists.mp ((SliceSearch.succeeds ..).mpr capacity)
  exact ⟨out,win,winner _ _ _ _ bounded win⟩

end SliceRoles
