import SourceValues
import Finite
open Editor Header Versions Dynamic PackageInput Resident Acquisition
namespace VersionOptic

private def headQuery : Query Format := .bytes ⟨0,64⟩ fun b => .done (format b)

private theorem headFormat (b : ByteArray) : headQuery.run b = format b := by
  have byte (i : Nat) (hi : i < 64) : (b.extract 0 64)[i]? = b[i]? := by
    by_cases h : i < b.size
    · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
    · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
  change format (b.extract 0 64) = format b
  simp only [format,byte 4 (by decide),byte 5 (by decide)]

def origin (src : ByteArray) := do
  let table ← Section.site src ".gnu.version_r".toUTF8
  let ns ← Section.site src ".dynstr".toUTF8
  let f := format src
  return (table.entry.file,← f.read src (table.entry.base+f.pick 28 44) 4,ns.entry.file.bytes src)

def Published (src : ByteArray) (name : String) : Prop :=
  ∃ ws area n pool choice, prediction src (replaceNeeded [(old.toUTF8,name.toUTF8)]) = .ok ws ∧
    origin src = .ok (area,n,pool) ∧ firstStored pool 53 name.toUTF8 = some choice ∧
    words (emit src ws) area.pos area.len n false = .ok [(true,area.pos+4,choice),(false,area.pos+24,22)]

private def verified (p : Prop) [Decidable p] := if h : p then some (PLift.up h) else none

def qualification (src : ByteArray) (name : String) : Option (PLift (Published src name)) := do
  let ⟨ws,hws⟩ ← (witness (prediction src (replaceNeeded [(old.toUTF8,name.toUTF8)]))).toOption
  let ⟨(area,n,pool),hsrc⟩ ← (witness (origin src)).toOption
  let some choice := firstStored pool 53 name.toUTF8 | none
  let ⟨chosen⟩ ← verified (firstStored pool 53 name.toUTF8 = some choice)
  let f := format src
  let ⟨bounds⟩ ← verified (∀ w ∈ ws, w.1+w.2.size ≤ src.size)
  let ⟨head⟩ ← verified (Fit.Local.permits headQuery src ws = true)
  let ⟨structural⟩ ← verified (Fit.Local.permits (sites f src.size area.pos area.len n false).run src ws = true)
  let ⟨values⟩ ← verified ((originalValues src ws f area.pos area.len n false).toOption =
    some [(true,area.pos+4,choice),(false,area.pos+24,22)])
  have fmt : format (emit src ws) = format src := by
    simpa only [headFormat] using Fit.Local.same _ _ _ head
  have nums := sourceValues src ws f area.pos area.len n false bounds structural
  return ⟨ws,area,n,pool,choice,hws,hsrc,chosen,by
    unfold words; rw [fmt,nums]
    cases eq : originalValues src ws f area.pos area.len n false <;> simp_all [Except.toOption]⟩

private theorem qualifies : [independent,high].all (fun src => requests.all fun name => (qualification src name).isSome) := by native_decide

theorem versionedPackage (src : ByteArray) (source : src ∈ [independent,high]) (name : String) (request : name ∈ requests) :
    Resident.Result src old name ∧ Published src name :=
  ⟨packageFile _ source _ request, ((qualification src name).get
    (List.all_eq_true.mp (List.all_eq_true.mp qualifies src source) name request)).down⟩
end VersionOptic
#print axioms VersionOptic.sourceValues
#print axioms VersionOptic.versionedPackage
