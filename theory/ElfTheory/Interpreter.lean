import ElfTheory.Dependent
import Editor.AreaQuery

/-! Linux v6.12 fs/binfmt_elf.c lines 868–900. The interpreter selected by the kernel
    must end in NUL, but the pathname passed to open_exec stops at its *first* NUL. -/

namespace ElfTheory.Interpreter
open Coordinates Editor.Header Acquisition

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
private def field (n : Nat) (fmt : Format) (rows : List ByteArray) : Option (Field (Fin n)) := do
  let row ← rows.find? fun r => (fmt.read r 0 4).toOption == some 3
  let pos ← (fmt.read row (fmt.rowOffset true) fmt.width).toOption
  let len ← (fmt.read row (fmt.rowSize true) fmt.width).toOption
  if h : 2 ≤ len ∧ len ≤ 4096 ∧ pos+len ≤ n then
    return ⟨(List.finRange (len-1)).map (fun i => .inl ⟨pos+i.val,by omega⟩), .inl ⟨pos+len-1,by omega⟩⟩
  else none

/-- The original header and every raw program row form the file-dependent trace.
    Only the first PT_INTERP supplies the pathname's offset and extent. -/
private def selection (n : Nat) : Query (Option (Field (Fin n))) :=
  .bytes ⟨0,64⟩ fun head => match (programRows head n).toOption with
    | none => .done none
    | some (fmt,rows) => do
      let records ← rows.mapM fun row => Query.bytes ⟨row,fmt.stride true⟩ .done
      return field n fmt records

def elect (file : Vector UInt8 n) := (selection n).run (bytes file)
def readFile (file : Vector UInt8 n) := (elect file).bind (·.read file.get)

private def covered (spans : List Area) (i : Fin n) :=
  spans.any fun a => a.pos ≤ i.val && i.val < a.stop

def metadata (src : Vector UInt8 n) := covered (n:=n) ((selection n).spans (bytes src))

private theorem elect_congr (src out : Vector UInt8 n)
    (keep : ∀ c, metadata src c → src.get c = out.get c) : elect src = elect out := by
  apply Eq.symm
  apply (selection n).locality
  intro a mem
  apply Area.bytes_eq_of_getElem? (by simp [bytes,ByteArray.size])
  intro i lo hi
  change out.toArray[i]? = src.toArray[i]?
  by_cases h : i < n
  · have kept := keep ⟨i,h⟩ (List.any_eq_true.mpr ⟨a,mem,by simpa using And.intro lo hi⟩)
    simpa [getElem?_pos,h,Vector.get] using congrArg some kept.symm
  · simp [getElem?_neg,h]

private def frame (src : Vector UInt8 n) (spans : List Area) (q : Request (Fin n) UInt8) : Prop :=
  ∀ d ∈ q, match d.1 with
    | .inl c => covered spans c → src.get c = d.2
    | .inr _ => True

/-- All requested assignments, including other readers, enter the original trace. -/
abbrev Framed (src : Vector UInt8 n) := frame src ((selection n).spans (bytes src))

instance (src : Vector UInt8 n) (spans : List Area) (q : Request (Fin n) UInt8) : Decidable (frame src spans q) := by
  unfold frame
  have (d : Probe (Fin n) UInt8 × UInt8) : Decidable (match d.1 with
      | .inl c => covered spans c → src.get c = d.2 | .inr _ => True) := by
    rcases d with ⟨p,v⟩; cases p <;> infer_instance
  infer_instance

def edit? (src : Vector UInt8 n) (path : List UInt8) (keep : Request (Fin n) UInt8 := []) := do
  let f ← elect src
  let qs := Dependent.both (f.inverse.compile path) [keep]
  return Vector.ofFn (← Dependent.solve? (qs.filter (Framed src ·)) src.get)

theorem edit_of_source (src : Vector UInt8 n) (e : elect src = some f)
    (req : f.requirements path = some ds) (consistent : Consistent (ds ++ keep))
    (frame : Framed src (ds ++ keep)) :
    edit? src path keep = some (Vector.ofFn (update (ds ++ keep) src.get)) := by
  simp [edit?,e,Field.inverse,req,Dependent.both,Dependent.solve?,frame,Coordinates.solve?,consistent]

/-- The independently checked source conditions suffice. The emitted file re-elects its
    own directory and returns the requested pathname, along with every other enrolled result. -/
theorem realizes (src : Vector UInt8 n) (e : elect src = some f)
    (req : f.requirements path = some ds) (consistent : Consistent (ds ++ keep))
    (frame : Framed src (ds ++ keep)) :
    ∃ out, edit? src path keep = some out ∧ readFile out = some path ∧ Satisfies keep out.get := by
  let out := Vector.ofFn (update (ds ++ keep) src.get)
  have get : out.get = update (ds ++ keep) src.get := by funext i; simp [out, Vector.get,Fin.cast]
  have built : edit? src path keep = some out := edit_of_source src e req consistent frame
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
