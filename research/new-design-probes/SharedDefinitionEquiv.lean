import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/- A fixed-width shared description, not an ELF parser.
   No independently authored read/write functions appear in a schema. -/
namespace SharedDefinitionProbe

inductive Description where
  | opaque (width : Nat)
  | pair (left right : Description)

def Description.width : Description → Nat
  | .opaque n => n
  | .pair l r => l.width + r.width

def Description.Meaning : Description → Type
  | .opaque n => Fin n → UInt8
  | .pair l r => l.Meaning × r.Meaning

-- One constructive reversible interpretation of each description.
def Description.interpret (d : Description) : (Fin d.width → UInt8) ≃ d.Meaning :=
  match d with
  | .opaque _ => Equiv.refl _
  | .pair l r =>
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl UInt8)).trans <|
      (Equiv.sumArrowEquivProdArrow (Fin l.width) (Fin r.width) UInt8).trans <|
        Equiv.prodCongr l.interpret r.interpret

-- These operations are projections of that same description interpretation.
abbrev read (d : Description) := d.interpret
abbrev write (d : Description) := d.interpret.symm

theorem roundtripBytes (d : Description) (bytes : Fin d.width → UInt8) :
    write d (read d bytes) = bytes := d.interpret.symm_apply_apply bytes

theorem roundtripMeaning (d : Description) (value : d.Meaning) :
    read d (write d value) = value := d.interpret.apply_symm_apply value

-- A semantic field AND its complement are retained by the description.
def fieldWithResidual := Description.pair (.opaque 1) (.opaque 3)

def editFirst (bytes : Fin fieldWithResidual.width → UInt8) (v : UInt8) :=
  let old := read fieldWithResidual bytes
  write fieldWithResidual ((fun _ => v), old.2)

theorem editMeaning (bytes : Fin fieldWithResidual.width → UInt8) (v : UInt8) :
    read fieldWithResidual (editFirst bytes v) =
      ((fun _ => v), (read fieldWithResidual bytes).2) :=
  fieldWithResidual.interpret.apply_symm_apply _

-- Only the first byte changes; original unmodeled bytes remain available.
#eval (List.finRange 4).map fun i => editFirst (fun j => UInt8.ofNat (10+j.val)) 99 i

-- Existing library machinery also transports genuinely dependent meanings.
-- It does not discover a byte layout or a parser for such a family.
def dependentInterpretation {Tag : Type} {Wire Value : Tag → Type}
    (perTag : ∀ t, Wire t ≃ Value t) : (Σ t, Wire t) ≃ (Σ t, Value t) :=
  Equiv.sigmaCongrRight perTag

end SharedDefinitionProbe
