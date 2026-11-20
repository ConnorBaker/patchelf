import Patchelf.Elf.Schemas
namespace Patchelf.Research.NeedCanonical
open Elf

def materialize (f : α → Bool → β) : List α → List β
  | [] => []
  | x :: xs => f x (!xs.isEmpty) :: materialize f xs

@[simp] theorem materialize_length (f : α → Bool → β) (xs : List α) :
    (materialize f xs).length = xs.length := by induction xs <;> simp [materialize , *]

theorem map_materialize (f : α → Bool → β) (g : β → γ) (h : α → γ)
    (eq : ∀ x b, g (f x b) = h x) (xs : List α) :
    (materialize f xs).map g = xs.map h := by induction xs <;> simp [materialize, *]

def auxMeaning (x : Vernaux) := (x.vna_hash,x.vna_flags,x.vna_other,x.vna_name)
def meaning (r : Verneed) := (r.vn_version,r.vn_file,r.aux.map auxMeaning)
def canonicalAux (xs : Array Vernaux) := (materialize (fun a more =>
  {a with vna_next := if more then 16 else 0}) xs.toList).toArray
def auxBytes (xs : Array Vernaux) := writeArray Vernaux.write (canonicalAux xs)
@[simp] theorem canonicalAux_size (xs : Array Vernaux) : (canonicalAux xs).size = xs.size := by simp [canonicalAux]
def header (r : Verneed) (more : Bool) : Verneed :=
  {r with vn_cnt := r.aux.size.toUInt16, vn_aux := if r.aux.isEmpty then 0 else 16,
          vn_next := if more then (16*(1+r.aux.size)).toUInt32 else 0, aux := canonicalAux r.aux}
def layout (rows : Array Verneed) := (materialize header rows.toList).toArray
def payload (rows : Array Verneed) := writeArray Verneed.write (layout rows)
def Fits (rows : Array Verneed) := ∀ r ∈ rows, r.aux.size < 65536
end Patchelf.Research.NeedCanonical
