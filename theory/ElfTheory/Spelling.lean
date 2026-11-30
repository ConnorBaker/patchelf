import ElfTheory.Indirect
import ElfTheory.Word

namespace ElfTheory.Spelling
open Coordinates

/-- A single byte assignment supplies both the index and its bounded string table. -/
def pool (pos len : Nat) (file : Nat → UInt8) : ByteArray :=
  ((List.range' pos len).map file).toByteArray

def atIndex (pos len i : Nat) (file : Nat → UInt8) : Option ByteArray :=
  Indirect.spelling (pool pos len file) i

def readAt (word width pos len : Nat) (file : Nat → UInt8) :=
  atIndex pos len (Word.valueAt file word width) file

private def bytesAndNul (p : Nat) (xs : List UInt8) : Request Nat UInt8 :=
  ((xs ++ [0]).zipIdx p).map fun (b,i) => (.inl i,b)

/-- Demand exactly the requested bytes and the first NUL in the bounded pool. -/
def requirements (pos len i : Nat) (name : ByteArray) : Option (Request Nat UInt8) :=
  if i+name.size < len ∧ 0 ∉ name.data then some (bytesAndNul (pos+i) name.data.toList) else none

private theorem requests_iff (xs : List UInt8) (pos : Nat) (file : Nat → UInt8) :
    Satisfies ((xs.zipIdx pos).map fun (b,i) => (.inl i,b)) file ↔
      (List.range' pos xs.length).map file = xs := by
  induction xs generalizing pos with
  | nil => simp [Satisfies]
  | cons x xs ih =>
    simp [List.range'_succ,Satisfies,Probe.read,List.mem_cons,forall_eq_or_imp] at ih ⊢
    grind

theorem table_iff (t name : ByteArray) (i : Nat) :
    Indirect.spelling t i = some name ↔ 0 ∉ name.data ∧ t.extract i (i+(name.size+1)) = name.push 0 := by
  rw [← Editor.StringPool.lookup_iff_wire]
  unfold Indirect.spelling
  cases Editor.StringPool.lookup t i <;> simp [Except.toOption]

theorem at_iff (pos len i : Nat) (file : Nat → UInt8) (name : ByteArray) :
    atIndex pos len i file = some name ↔
      ∃ q, requirements pos len i name = some q ∧ Satisfies q file := by
  rw [atIndex,table_iff]
  by_cases fits : i+name.size < len
  · have bound : name.size+1 ≤ len-i := by omega
    by_cases clean : 0 ∉ name.data <;> simp [requirements,fits,clean,bytesAndNul,requests_iff,pool,ByteArray.ext_iff,← Array.toList_inj,
      ByteArray.data_extract,ByteArray.data_push,List.extract,← List.map_take,← List.map_drop,
      List.drop_range',List.take_range'_of_length_ge bound]
  · have short : (pool pos len file).extract i (i+(name.size+1)) ≠ name.push 0 := by
      intro eq
      have h := congrArg ByteArray.size eq
      simp [pool,ByteArray.size_extract] at h
      omega
    simp [requirements,fits,short]

theorem requirements_bounds (h : requirements pos len j name = some q) :
    j < len ∧ ∀ i b, (.inl i,b) ∈ q → pos ≤ i ∧ i < pos+len := by
  unfold requirements at h
  split at h <;> simp_all only [Option.some.injEq,reduceCtorEq]
  subst q
  refine ⟨by omega,?_⟩
  intro i b hp
  simp [bytesAndNul,List.mem_map] at hp
  obtain ⟨_,_,m,rfl,rfl⟩ := hp
  have low := List.le_snd_of_mem_zipIdx m
  have bounds := List.snd_lt_add_of_mem_zipIdx m
  simp at low bounds
  omega

structure Target where
  pos : Nat
  len : Nat
  want : Option ByteArray

def Target.claim (p : Target) (i : Nat) := p.want.bind (Spelling.requirements p.pos p.len i)

private def sheets (ts : List Target) (i : Nat) : Option (Request Nat UInt8) :=
  ts.foldr (fun t tail => (t.claim i).bind fun h => tail.map (h ++ ·)) (some [])

private theorem sheets_iff (terms : List Target) (i : Nat) (P : _ → Prop) :
    (∃ q, sheets terms i = some q ∧ ∀ b ∈ q, P b) ↔
      ∀ t ∈ terms, ∃ q, t.claim i = some q ∧ ∀ b ∈ q, P b := by
  induction terms with
  | nil => simp [sheets]
  | cons t ts ih =>
    rw [List.forall_mem_cons,← ih]
    simp only [sheets,List.foldr_cons,Option.bind_eq_some_iff,Option.map_eq_some_iff]
    grind
def packet (slot : Nat × Nat) (terms : List Target) (i : Nat) :=
  if i < 256^slot.2 then (sheets terms i).map (Word.requestAt slot.1 i slot.2 ++ ·) else none

theorem packet_iff (s : Nat × Nat) (ts : List Target) (i : Nat) (P : _ → Prop) :
    (∃ q, packet s ts i = some q ∧ ∀ b ∈ q, P b) ↔
      i < 256^s.2 ∧ (∀ b ∈ Word.requestAt s.1 i s.2, P b) ∧
      ∀ t ∈ ts, ∃ q, t.claim i = some q ∧ ∀ b ∈ q, P b := by
  rw [← sheets_iff]
  by_cases h : i < 256^s.2 <;> simp [packet,h, Option.map_eq_some_iff]
  grind

theorem pool_file (src : ByteArray) (pos len : Nat) (fits : pos+len ≤ src.size) :
    pool pos len (fun i => src[i]?.getD 0) = src.extract pos (pos+len) := by
  apply ByteArray.ext_getElem
  · simp [pool,ByteArray.size_extract,Nat.min_eq_left fits]
  · intro i hi _
    have ok : pos+i < src.size := by simp [pool] at hi; omega
    simp [pool,ByteArray.getElem_eq_getElem_data,ByteArray.data_extract,ok]

/-- On resident extents the coordinate interpretation equals the concrete bounded file read. -/
theorem readAt_file (src : ByteArray) (word width pos len : Nat)
    (hw : word+width ≤ src.size) (hp : pos+len ≤ src.size) :
    readAt word width pos len (fun i => src[i]?.getD 0) =
      (Word.readAt src word width).bind (Indirect.spelling (src.extract pos (pos+len))) := by
  simp [readAt,atIndex,pool_file src pos len hp,Word.readAt,hw]

end ElfTheory.Spelling
