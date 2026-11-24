import Editor.WirePair
open Editor
/-- Properly paired derived encoders and decoders agree on this concrete DYNAMIC row. -/
example : [false,true].all (fun wide => [false,true].all fun msb =>
    let c := WirePair.codec ⟨wide,msb⟩
    ((c.1 (c.2 (1,257))).toOption == some (1,257))) = true := rfl

/-- Width and successful decoding alone do not determine the word. Both directions
    here use a genuine package instance for exactly the same UInt32 field type. -/
example : (WirePair.codec ⟨false,true⟩).1 ((WirePair.codec ⟨false,false⟩).2 (1,257)) =
    .ok (16777216,16842752) := rfl
