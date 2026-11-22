import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI StoredNeeded
namespace StoredSelection
theorem offered {a : FlagArgs} {opts : Options} {input : ByteArray} {alternative : Option StoredAlternative}
    {ready : {r : ByteArray × Option ByteArray // checkFileContext opts input r.1 = .ok ()}} (h : alternative.bind (admittedStored? a opts input) = some ready) :
    selectStored a opts path input alternative = commitChecked a opts path input ready.val ready.property := by
  simp [selectStored,h]

theorem declined (h : alternative.bind (admittedStored? a opts input) = none) :
    selectStored a opts path input alternative = ordinaryFlagInput a opts path input := by
  simp [selectStored,h]

theorem unregistered : selectStored a opts path input none = ordinaryFlagInput a opts path input := rfl

theorem afterRead : flagFile a opts path alternative =
    (IO.FS.readBinFile path >>= fun input => selectStored a opts path input alternative) := rfl

theorem scheduled {src text : ByteArray} {words : Words} {frame spans : List Span} {choose : StoredAlternative}
    {variation : Option ({i : Fin (emit src words).size // spans.any (fun s => s.pos ≤ i.val && i.val < s.pos+s.len)} × UInt8)}
    (h : choose src text (emit src words) spans = some variation)
    (extra : Words := variation.toList.map fun (p,b) => (⟨p.val.val,1⟩,⟨#[b]⟩))
    (exactExtra : extra = variation.toList.map fun (p,b) => (⟨p.val.val,1⟩,⟨#[b]⟩) := by rfl)
    (licensed : Licensed src (extra ++ words) frame) :
    storedOffer src text words frame spans choose = .ok (emit src (extra ++ words)) ∧
      ∀ r ∈ frame, r.bytes (emit src (extra ++ words)) = r.bytes src := by
  subst extra
  constructor
  · simp only [storedOffer,h,DynamicRows.write_useful licensed]
  · exact fun _ member => emit_read licensed member
end StoredSelection
