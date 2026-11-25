import ElfTheory.Dependent
import Editor.Header

/-! Linux v6.12 fs/binfmt_elf.c lines 868–900. The interpreter selected by the kernel
    must end in NUL, but the pathname passed to open_exec stops at its *first* NUL. -/

namespace ElfTheory.Interpreter
open Coordinates

/-- File coordinates for the complete elected PT_INTERP extent, with the final byte separate. -/
structure Field (C : Type u) where
  body : List (Probe C UInt8)
  last : Probe C UInt8

def Field.read (f : Field C) (file : C → UInt8) : Option (List UInt8) :=
  if 0 < f.body.length ∧ f.body.length < 4096 ∧ f.last.read file = 0 then
    some ((f.body.map (·.read file)).takeWhile (· != 0)) else none

/-- Stop constraining the body once the pathname and its first NUL fit. -/
def Field.requirements (f : Field C) (path : List UInt8) : Option (Request C UInt8) :=
  if 0 < f.body.length ∧ f.body.length < 4096 ∧ path.length ≤ f.body.length ∧ 0 ∉ path then
    some ((f.last,0) :: f.body.zip (path ++ [0])) else none

private theorem body_iff (cs : List (Probe C UInt8)) (path : List UInt8) (file : C → UInt8) :
    (path.length ≤ cs.length ∧ 0 ∉ path ∧ Satisfies (cs.zip (path ++ [0])) file) ↔
    (cs.map (·.read file)).takeWhile (· != 0) = path := by
  induction cs generalizing path with
  | nil => cases path <;> simp [Satisfies]
  | cons c cs ih =>
    cases path with
    | nil => by_cases h : c.read file = 0 <;> simp_all [Satisfies]
    | cons a as =>
      by_cases h : c.read file = 0 <;>
        simp_all [Satisfies, List.mem_cons, forall_eq_or_imp] <;> grind

private theorem cons_iff (d : Probe C UInt8 × UInt8) (ds : Request C UInt8) (file : C → UInt8) :
    Satisfies (d :: ds) file ↔ d.1.read file = d.2 ∧ Satisfies ds file := by
  simp only [Satisfies, List.mem_cons, forall_eq_or_imp]

theorem read_iff (f : Field C) (file : C → UInt8) (path : List UInt8) :
    f.read file = some path ↔ ∃ ds, f.requirements path = some ds ∧ Satisfies ds file := by
  simp only [Field.read, Field.requirements]
  split <;> split <;> simp_all [← body_iff, cons_iff] <;> grind


/-- This read has at most one conjunctive inverse. Arbitrary other readers can alias its bytes. -/
def Field.inverse (f : Field C) : Dependent.Inverse f.read where
  compile path := (f.requirements path).toList
  exact_iff file path := by cases e : f.requirements path <;> simp [Dependent.Models, read_iff, e]

private def bytes (file : Vector UInt8 n) : ByteArray := ⟨file.toArray⟩
private def directory (file : Vector UInt8 n) :=
  (Editor.Header.programRows ((bytes file).extract 0 64) n).toOption
private def records (file : Vector UInt8 n) (fmt : Editor.Header.Format) (rows : List Nat) :=
  rows.map fun row => (bytes file).extract row (row + fmt.stride true)

/-- The first PT_INTERP in the ordered program directory, fully resident in the file. -/
def elect (file : Vector UInt8 n) : Option (Field (Fin n)) := do
  let (fmt,rows) ← directory file
  let row ← (records file fmt rows).find? fun r => (fmt.read r 0 4).toOption == some 3
  let pos ← (fmt.read row (fmt.rowOffset true) fmt.width).toOption
  let len ← (fmt.read row (fmt.rowSize true) fmt.width).toOption
  if h : 2 ≤ len ∧ len ≤ 4096 ∧ pos+len ≤ n then
    return ⟨(List.finRange (len-1)).map (fun i => .inl ⟨pos+i.val,by omega⟩), .inl ⟨pos+len-1,by omega⟩⟩
  else none

def readFile (file : Vector UInt8 n) := (elect file).bind (·.read file.get)

/-- Source windows held fixed by this representation. The complete header and
    program records suffice to re-elect the same span, including its extent. -/
def metadata (src : Vector UInt8 n) (i : Fin n) : Bool :=
  i.val < 64 || (directory src).any fun (fmt,rows) =>
    rows.any fun row => row ≤ i.val && i.val < row + fmt.stride true

private theorem window_congr (a b : Vector UInt8 n) (i j : Nat)
    (keep : ∀ c : Fin n, i ≤ c.val → c.val < j → a.get c = b.get c) :
    (bytes a).extract i j = (bytes b).extract i j := by
  apply ByteArray.ext_getElem (by simp [bytes,ByteArray.size])
  intro k ha hb
  have hsize := ByteArray.getElem_extract_aux ha
  simp [bytes,ByteArray.size] at hsize
  have hk := ha
  simp [bytes,ByteArray.size] at hk
  simp only [ByteArray.getElem_extract]
  exact keep ⟨i+k,hsize⟩ (by change i ≤ i+k; omega) (by change i+k < j; omega)

private theorem elect_congr (src out : Vector UInt8 n)
    (keep : ∀ c, metadata src c → src.get c = out.get c) : elect src = elect out := by
  have head := window_congr src out 0 64 (fun c _ h => keep c (by simp [metadata,h]))
  have dir : directory src = directory out := by simp [directory,head]
  cases d : directory src with
  | none => simp [elect,d,← dir]
  | some data =>
    obtain ⟨fmt,rs⟩ := data
    have eq : records src fmt rs = records out fmt rs := List.map_congr_left fun r mem =>
      window_congr src out r _ fun c lo hi => keep c (by
        simp only [metadata,d,Option.any_some,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true]
        exact Or.inr ⟨r,mem,by simp [lo,hi]⟩)
    simp [elect,← dir,d,eq]

/-- All requested assignments, including other readers, enter the metadata frame. -/
def Framed (src : Vector UInt8 n) (q : Request (Fin n) UInt8) : Prop :=
  ∀ d ∈ q, match d.1 with
    | .inl c => metadata src c → src.get c = d.2
    | .inr _ => True

instance (src : Vector UInt8 n) (q : Request (Fin n) UInt8) : Decidable (Framed src q) := by
  unfold Framed
  have (d : Probe (Fin n) UInt8 × UInt8) : Decidable (match d.1 with
      | .inl c => metadata src c → src.get c = d.2 | .inr _ => True) := by
    rcases d with ⟨p,v⟩; cases p <;> infer_instance
  infer_instance

def edit? (src : Vector UInt8 n) (path : List UInt8) (keep : Request (Fin n) UInt8 := []) := do
  let f ← elect src
  let qs := Dependent.both (f.inverse.compile path) [keep]
  return Vector.ofFn (← Dependent.solve? (qs.filter (Framed src ·)) src.get)

/-- The independently checked source conditions suffice. The emitted file re-elects its
    own directory and returns the requested pathname, along with every other enrolled result. -/
theorem realizes (src : Vector UInt8 n) (e : elect src = some f)
    (req : f.requirements path = some ds) (consistent : Consistent (ds ++ keep))
    (frame : Framed src (ds ++ keep)) :
    ∃ out, edit? src path keep = some out ∧ readFile out = some path ∧ Satisfies keep out.get := by
  let out := Vector.ofFn (update (ds ++ keep) src.get)
  have get : out.get = update (ds ++ keep) src.get := by funext i; simp [out, Vector.get,Fin.cast]
  have built : edit? src path keep = some out := by simp [out,edit?,e,Field.inverse,req,Dependent.both,Dependent.solve?,frame,Coordinates.solve?,consistent]
  have sat := (satisfies_update_iff (ds ++ keep) src.get).mpr consistent
  have eq := elect_congr src out fun c hm => by
    rw [get]
    by_cases touched : ∃ v, (.inl c,v) ∈ ds ++ keep
    · obtain ⟨v,h⟩ := touched
      exact (frame (.inl c,v) h hm).trans ((sat _ h).symm)
    · exact (unchanged (ds ++ keep) src.get c (by simpa using touched)).symm
  have pathRead := (read_iff f _ path).mpr ⟨ds,req,fun d hd => sat d (List.mem_append_left _ hd)⟩
  refine ⟨out,built,?_,?_⟩
  · simpa [readFile,← eq,e,get] using pathRead
  · rw [get]; exact fun d h => sat d (List.mem_append_right _ h)

/-- Successful file edits obey the same fresh reading without a post-edit premise. -/
theorem reread (src out : Vector UInt8 n) (ok : edit? src path keep = some out) :
    readFile out = some path ∧ Satisfies keep out.get := by
  cases e : elect src with
  | none => simp [edit?,e] at ok
  | some f =>
    cases req : f.requirements path with
    | none => simp [edit?,e,req,Field.inverse,Dependent.both,Dependent.solve?] at ok
    | some ds =>
      by_cases frame : Framed src (ds ++ keep) <;> by_cases c : Consistent (ds ++ keep) <;>
        try solve | simp [edit?,e,Field.inverse,req,Dependent.both,Dependent.solve?,frame,Coordinates.solve?,c] at ok
      obtain ⟨out',eq,law⟩ := realizes src e req c frame
      exact (Option.some.inj (ok.symm.trans eq)).symm ▸ law

end ElfTheory.Interpreter
