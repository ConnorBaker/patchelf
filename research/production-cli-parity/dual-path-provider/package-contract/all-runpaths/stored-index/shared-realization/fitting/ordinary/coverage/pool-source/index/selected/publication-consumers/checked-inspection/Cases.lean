import Attach
import Once
open Patchelf Patchelf.Elf ClassView MappedPathSet InspectReview
def main (argv : List String) : IO Unit := do
  let [normalFile, rolelessFile, brokenFile] := argv | throw (IO.userError "input roleless broken")
  let normal ← IO.FS.readBinFile normalFile
  let roleless ← IO.FS.readBinFile rolelessFile
  let broken ← IO.FS.readBinFile brokenFile
  let query := fun (label : String) (src text out : ByteArray) (empty : Bool) (expect : Except String ByteArray) => do
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "unregistered source")
    let a := (Certified.inspect src s text true out empty).map Subtype.val
    let b := (coreInspect src s text true out empty).map Subtype.val
    let c := (markedInspect src s text true out empty).map Subtype.val
    let d := (InspectOnce.inspect src s text true out empty).map Subtype.val
    let same := fun (x : Except String ByteArray) => match x, expect with
      | .ok l, .ok r => l == r
      | .error l, .error r => l == r
      | _, _ => false
    unless [a,b,c,d].all same do throw (IO.userError s!"{label}: {repr (a.map ByteArray.size)}")
    IO.println s!"{label}: {repr (a.map ByteArray.size)}"
  let wanted := "$ORIGIN/".toUTF8
  query "early request refusal" roleless wanted broken false (.error "no acquired DYNAMIC for requested path")
  query "empty operand reaches absent role" roleless {} {} false (.error "missing emitted path/name roles")
  query "empty operand reaches broken reader" roleless {} broken false (.error "missing linked string table")
  query "registered original with absent emitted role" normal wanted {} false (.error "missing emitted path/name roles")
  query "mismatched requested meaning" normal "absent".toUTF8 normal false (.error "requested path or retained symbol/string meaning changed")
  query "observed existing path" normal wanted normal false (.ok normal)
