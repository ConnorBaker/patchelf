import ElfTheory.Dependent
import ElfTheory.Indirect
import ElfTheory.Word

namespace ElfTheory.Spelling
open Coordinates Dependent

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

private def terminated (xs : List UInt8) : Option (List UInt8) :=
  (xs.findIdx? (· == 0)).map xs.take

private theorem terminated_cons (x : UInt8) (xs : List UInt8) :
    terminated (x::xs) = if x=0 then some [] else (terminated xs).map (x::·) := by
  by_cases h : x=0 <;> simp [terminated, List.findIdx?_cons, h, Option.map_map, Function.comp_def]

private theorem prefix_iff (file : Nat → UInt8) (pos n : Nat) (name : List UInt8) :
    terminated ((List.range' pos n).map file) = some name ↔
      name.length < n ∧ 0 ∉ name ∧ Satisfies (bytesAndNul pos name) file := by
  induction n generalizing pos name with
  | zero => simp [terminated]
  | succ n ih =>
    cases name with
    | nil => by_cases z : file pos = 0 <;> simp [List.range'_succ,terminated_cons,z,bytesAndNul,Satisfies,Probe.read]
    | cons x xs =>
      have tail := ih (pos+1) xs
      by_cases z : file pos = 0 <;>
        simp_all [List.range'_succ,terminated_cons,bytesAndNul,Satisfies,Probe.read,List.mem_cons,
          forall_eq_or_imp,Option.map_eq_some_iff] <;> grind

private theorem spelling_list (xs : List UInt8) (i : Nat) :
    (Indirect.spelling xs.toByteArray i).map (·.data.toList) = terminated (xs.drop i) := by
  simp only [Indirect.spelling,Editor.StringPool.lookup,Editor.StringPool.scan,List.data_toByteArray,
    List.toList_toArray,terminated]
  cases h : (xs.drop i).findIdx? (· == 0) with
  | none => simp [Except.toOption]
  | some k => simp [Except.toOption,ByteArray.data_extract,List.extract]

theorem at_iff (pos len i : Nat) (file : Nat → UInt8) (name : ByteArray) :
    atIndex pos len i file = some name ↔
      ∃ q, requirements pos len i name = some q ∧ Satisfies q file := by
  have proj {x : Option ByteArray} :
      x.map (·.data.toList) = some name.data.toList ↔ x = some name := by
    cases x <;> simp [ByteArray.ext_iff]
  rw [← proj,atIndex,pool,spelling_list,← List.map_drop,List.drop_range']
  simp only [Nat.mul_one,prefix_iff,Array.length_toList,ByteArray.size_data,Array.mem_toList_iff]
  have fits : name.size < len-i ↔ i+name.size < len := by omega
  rw [fits]
  unfold requirements
  split <;> grind

def atInverse (pos len i : Nat) : Inverse (atIndex pos len i) where
  compile name := (requirements pos len i name).toList
  exact_iff file name := by cases h : requirements pos len i name <;> simp [Models,at_iff,h]

private def wordInverse (word width : Nat) : Inverse (fun file => some (Word.valueAt file word width)) where
  compile i := if i < 256^width then [Word.requestAt word i width] else []
  exact_iff file i := by
    have lt := Word.valueAt_lt file word width
    split <;> rename_i h
    · simp [Models,Word.requestAt_iff _ _ _ _ h]
    · simp [Models]; omega

/-- Union over candidate offsets of the word and spelling requirements on the same file. -/
def inverseAt (word width pos len : Nat) : Inverse (readAt word width pos len) :=
  (wordInverse word width).bind (k := fun i => atIndex pos len i) (atInverse pos len)
    (List.range len) (by
      intro file i name _ h
      obtain ⟨q,hq,_⟩ := (at_iff ..).mp h
      unfold requirements at hq
      split at hq <;> simp_all <;> omega)

/-- Every constrained coordinate belongs to the selector word or its bounded pool. -/
theorem mem_bounds (hq : q ∈ (inverseAt word width pos len).compile name) (hd : (.inl i,b) ∈ q) :
    (word ≤ i ∧ i < word+width) ∨ (pos ≤ i ∧ i < pos+len) := by
  simp only [inverseAt,Inverse.bind,List.mem_flatMap,both,wordInverse,atInverse,List.mem_map,
    Option.mem_toList] at hq
  obtain ⟨j,_,x,hx,y,hy,rfl⟩ := hq
  split at hx <;> simp_all only [List.mem_singleton,List.not_mem_nil]
  subst x
  rcases List.mem_append.mp hd with hw | hp
  · exact .inl (Word.mem_requestAt _ _ _ hw)
  · unfold requirements at hy
    split at hy <;> simp_all only [Option.some.injEq,reduceCtorEq]
    subst y
    simp [bytesAndNul,List.mem_map] at hp
    obtain ⟨_,_,m,rfl,rfl⟩ := hp
    have low := List.le_snd_of_mem_zipIdx m
    have bounds := List.snd_lt_add_of_mem_zipIdx m
    simp at low bounds
    omega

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
