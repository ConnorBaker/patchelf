import Rows
namespace ElfDenotation.SharedFormat
open Growth Growth.FormatSpec ScalarDescriptionProbe

/-- Field syntax shared by actual extraction, checked interpretation and emission. -/
inductive FieldValue (R : Type) where
  | keep
  | literal (value : Nat)
  | reference (target : R)
  deriving DecidableEq

abbrev RowDecl (R : Type) := List (Slot × Nat × FieldValue R)

namespace RowDecl
variable {R : Type}

def schema : RowDecl R → Schema
  | [] => []
  | (slot,width,_)::rest => (slot,width)::schema rest

def references : (decl : RowDecl R) → Schema.Values decl.schema → List (R × Nat)
  | [], _ => []
  | (_,_,mode)::rest, row =>
      (match mode with | .reference ref => [(ref,row.1.val)] | _ => []) ++
        references rest row.2

def accepts : (decl : RowDecl R) → Schema.Values decl.schema → Bool
  | [], _ => true
  | (_,_,mode)::rest, row =>
      (match mode with | .literal value => row.1.val == value | _ => true) &&
        accepts rest row.2

def instantiate : (decl : RowDecl R) → (R → Nat) → Schema.Values decl.schema →
    Except String (Schema.Values decl.schema)
  | [], _, _ => .ok PUnit.unit
  | (_,width,mode)::rest, eval, row => do
      let head ← match mode with
        | .keep => pure row.1
        | .literal value =>
            if fits : value < 256^width then pure (⟨value,fits⟩ : Fin (256^width))
            else throw "literal exceeds declared field width"
        | .reference ref =>
            if fits : eval ref < 256^width then pure (⟨eval ref,fits⟩ : Fin (256^width))
            else throw "reference exceeds declared field width"
      let tail ← instantiate rest eval row.2
      return (head,tail)

def read (decl : RowDecl R) (source : Buffer) (order : ByteOrder)
    (offset : Nat) : Except String (Schema.Values decl.schema) := do
  let row ← ((Schema.readRow order decl.schema offset).run source).value
  if accepts decl row then return row else throw "declared literal mismatch"

theorem read_facts (decl : RowDecl R) (source : Buffer) (order : ByteOrder)
    (offset : Nat) (row : Schema.Values decl.schema)
    (success : read decl source order offset = .ok row) :
    ((Schema.readRow order decl.schema offset).run source).value = .ok row ∧
      accepts decl row = true := by
  cases actual : ((Schema.readRow order decl.schema offset).run source).value with
  | error error => simp [read,actual,Bind.bind,Except.bind] at success
  | ok observed =>
    simp only [read,actual,Bind.bind,Except.bind] at success
    split at success
    next accepted => cases success; exact ⟨rfl,accepted⟩
    next => cases success

theorem read_accepts (decl : RowDecl R) (source : Buffer) (order : ByteOrder)
    (offset : Nat) (row : Schema.Values decl.schema)
    (success : read decl source order offset = .ok row) : accepts decl row = true :=
  (read_facts decl source order offset row success).2

def emit (decl : RowDecl R) (source : Buffer) (order : ByteOrder)
    (eval : R → Nat) (row : Schema.Values decl.schema) : Except String Buffer := do
  let fresh ← instantiate decl eval row
  return Schema.emitRow order decl.schema source fresh

/-- The emitted row respects every literal in the declaration. -/
theorem instantiate_accepts (decl : RowDecl R) (eval : R → Nat)
    (before after : Schema.Values decl.schema)
    (success : instantiate decl eval before = .ok after) : accepts decl after = true := by
  induction decl with
  | nil => rfl
  | cons column rest ih =>
    rcases column with ⟨slot,width,mode⟩
    cases mode with
    | keep =>
      cases tail : instantiate rest eval before.2 with
      | error error => simp [instantiate,tail,Bind.bind,Except.bind,Pure.pure,Except.pure] at success
      | ok tail =>
        simp only [instantiate,Bind.bind,Except.bind,tail,Except.pure,Pure.pure] at success
        cases success
        simpa [accepts] using ih _ _ tail
    | literal value =>
      by_cases fits : value < 256^width
      · cases tail : instantiate rest eval before.2 with
        | error error => simp [instantiate,fits,tail,Bind.bind,Except.bind,Pure.pure,Except.pure] at success
        | ok tail =>
          simp only [instantiate,fits,↓reduceDIte,Bind.bind,Except.bind,tail,Except.pure,Pure.pure] at success
          cases success
          simpa [accepts] using ih _ _ tail
      · simp [instantiate,fits,Bind.bind,Except.bind] at success
    | reference ref =>
      by_cases fits : eval ref < 256^width
      · cases tail : instantiate rest eval before.2 with
        | error error => simp [instantiate,fits,tail,Bind.bind,Except.bind,Pure.pure,Except.pure] at success
        | ok tail =>
          simp only [instantiate,fits,↓reduceDIte,Bind.bind,Except.bind,tail,Except.pure,Pure.pure] at success
          cases success
          simpa [accepts] using ih _ _ tail
      · simp [instantiate,fits,Bind.bind,Except.bind] at success

theorem read_emitted (decl : RowDecl R) (source : Buffer) (order : ByteOrder)
    (eval : R → Nat) (before after : Schema.Values decl.schema)
    (success : instantiate decl eval before = .ok after) :
    read decl (Schema.emitRow order decl.schema source after) order source.size = .ok after := by
  simp only [read]
  rw [Schema.readRow_emitRow]
  simp only [Bind.bind,Except.bind]
  rw [instantiate_accepts decl eval before after success]
  rfl

end RowDecl

def referenceValue [DecidableEq R] (refs : List (R × Nat)) (wanted : R) : Except String Nat :=
  match refs.filter (fun item => decide (item.1 = wanted)) with
  | [(_,value)] => .ok value
  | _ => .error "reference occurrence is absent or ambiguous"

#print axioms RowDecl.read_facts
#print axioms RowDecl.instantiate_accepts
#print axioms RowDecl.read_emitted
end ElfDenotation.SharedFormat
