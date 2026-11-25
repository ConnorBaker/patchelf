import ExportView
open Editor Header Dynamic
open private VersionObservation.region from ExportView
namespace BoundedRoot

/-- Relate a supplied compiled table address to the original ELF's unique PT_DYNAMIC. -/
def original (src : ByteArray) : Except String Nat := do
  let [p] := (← Section.rows src true).2.toList.filter (·.kind == 2) | throw "ambiguous original DYNAMIC"
  return p.va

inductive Reading where
  | absent | missingBound | name (bytes : ByteArray)
  deriving BEq, DecidableEq

/-- Fixed-address glibc ET_EXEC client in a compatible 4 KiB world. Each read is
    backed by the file. The first DT_NULL may lie past the original DYNAMIC extent. -/
def read (v : View) (root : Nat) : Except String Reading := do
  let f := format (v.read 0 64)
  let (_,ps) ← Section.rows v true
  unless f.wide && !f.big && (← View.field v f 16 2) == 2 && (← View.field v f 18 2) == 183 &&
    compatible ps 4096 do throw "expected AArch64 fixed-address program"
  let fieldAt := fun va => do View.field v f (← VersionObservation.region ps va 8).pos 8
  let mut pointer := none
  let mut size := none
  let mut path := none
  for i in [:v.size/8+1] do
    let atVA := root+16*i
    match ← fieldAt atVA with
    | 5 => pointer := some (← fieldAt (atVA+8))
    | 10 => size := some (← fieldAt (atVA+8))
    | 29 => path := some (← fieldAt (atVA+8))
    | 0 =>
      let some offset := path | return .absent
      let some addr := pointer | return .missingBound
      let some bound := size | return .missingBound
      if addr == 0 || offset ≥ bound then return .missingBound
      let n := bound-offset
      let bytes := v.area (← VersionObservation.region ps (addr+offset) n)
      unless bytes.size == n do throw "partial RUNPATH bound"
      return ((StringPool.lookup bytes 0).toOption.map Reading.name).getD .missingBound
    | _ => pure ()
  throw "original root has no mapped terminator"

def Changed (src out requested : ByteArray) : Prop := ∃ root,
  original src = .ok root ∧ read (.source src) root = .ok .absent ∧
  read (.source out) root = .ok (.name requested)

def changed (src base : ByteArray) (ws : Writes) (requested : ByteArray) :
    Option (PLift (Changed src (emit base ws) requested)) := do
  let ⟨root,elected⟩ ← (witness (original src)).toOption
  let ⟨was⟩ ← FileReading.verified ((read (.source src) root).toOption = some .absent)
  let ⟨now⟩ ← FileReading.verified ((read (View.schedule base ws) root).toOption = some (.name requested))
  return ⟨root,elected,FileReading.okOfSome was,by simpa only [View.schedule_eq] using FileReading.okOfSome now⟩
end BoundedRoot
