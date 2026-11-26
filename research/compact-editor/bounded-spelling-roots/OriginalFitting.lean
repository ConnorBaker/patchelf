import OriginalFittingSource

open ElfTheory ElfTheory.OriginalFitting Editor.Header

def certificate? (src name : ByteArray) (force : Bool) :
    Option {bs : ByteArray // Addition.setPath? src name force = some bs ∧
      Addition.PathEffect src name force ∧ Removal.observe bs = Removal.observe src} := do
  if changed : Addition.changesPath? src name force = some true then
    let ⟨s,fit⟩ ← source? src name force
    return ⟨emit src s.writes,Addition.path_fitting_from_source changed fit⟩
  else none

def main : List String → IO UInt32
  | [src,requested,output] => do
    let original ← IO.FS.readBinFile src
    let some ⟨out,_⟩ := certificate? original requested.toUTF8 false | return 1
    IO.FS.writeBinFile output out
    return 0
  | _ => return 2
