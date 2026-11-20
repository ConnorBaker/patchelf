import Patchelf.Elf.RuntimePathStop
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded StoredRunpath
structure Plan (src : ByteArray) where
  source : Read
  reading : read src = .ok source
  licensed : Licensed src (source.words src) (source.frame src)
  scan : Prefix src (source.words src) (source.frame src) source.head (source.rows.filter DynamicRows.retained)

def Plan.output (p : Plan src) := emit src (p.source.words src)

def Ready (src : ByteArray) (r : Read) : Prop :=
  Licensed src (r.words src) (r.frame src) ∧
    (prefix? src (r.words src) (r.frame src) r.head (r.rows.filter DynamicRows.retained)).isSome

def planAt (src : ByteArray) (r : Read) (reading : read src = .ok r) : Except String (Plan src) := do
  if licensed : Licensed src (r.words src) (r.frame src) then
    match prefix? src (r.words src) (r.frame src) r.head (r.rows.filter DynamicRows.retained) with
    | some proof => return ⟨r,reading,licensed,proof.down⟩
    | none => throw "path stop would discard a retained DYNAMIC row"
  else throw "path stop conflicts with an elected source read"

/-- Failed acquisition is an error; absence follows from the original scan. -/
def scannedRemoval (src : ByteArray) : Except String ByteArray := do
  match reading : read src with
  | .error e => throw e
  | .ok r =>
    if r.rows.all DynamicRows.retained then return src
    else return (← planAt src r reading).output
end Patchelf.Elf.ClassView.RuntimePathStop
