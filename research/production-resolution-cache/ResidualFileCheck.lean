import ResidualFile
import CarrierWidth

open Editor.Header Editor.ResolutionNote ResidualFile

private def retainedMarker (s : NoteState) (marker : List UInt8) :
    Option (PLift (∀ src : ByteArray, state src = s → marker <:+: src.data.toList)) :=
  match hs : s.2 with
  | none => none
  | some (_,ps) => ps.attach.findSome? fun ⟨(nominal,_),member⟩ =>
    if h : marker <:+: nominal.data.toList then
      some ⟨fun _ eq => CarrierWidth.retained_infix ((congrArg Prod.snd eq).trans hs) member h⟩
    else none

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := (← IO.getEnv "ELF_RESIDUAL").get!
  for label in args do
    let src ← IO.FS.readBinFile (dir / (label ++ ".so"))
    let extra := ((← IO.getEnv "ELF_HELD_BYTE") >>= String.toNat?).toList.map (Area.mk · 1)
    let clear := (← IO.getEnv "ELF_KEEP_NAMED_BYTES").isNone
    let some m := OccurrenceErase.interpret src | throw (IO.userError s!"{label}: occurrence")
    let want := OccurrenceErase.residual m
    if let some key ← IO.getEnv "ELF_NOTE_MARKER" then
      unless key.toUTF8.size == 32 && (retainedMarker want key.toUTF8.data.toList).isSome == (label == "shared-owned") do
        throw (IO.userError s!"{label}: nominal marker certificate")
    let some p := bind? src m extra clear | do
      let conflict := m.2.any fun (record,pages) => (OccurrenceErase.programWidth 0 record pages).isNone
      throw (IO.userError s!"{label}: binding refused, incompatible widths={conflict}")
    let some out := erase? src extra clear | do
      let failed := p.held.filter fun a => !preserves src [a] p.writes
      throw (IO.userError s!"{label}: room={p.room src}, agreement={answer (p.claims src) (noteState src.size) == some want}, incompatible original areas {failed.map fun a => (a.pos,a.len)}")
    unless state out == want && src.size == out.size && p.held.all (fun a => a.bytes out == a.bytes src) do
      throw (IO.userError s!"{label}: published observation")
    IO.FS.writeBinFile (dir / (label ++ "-actual.so")) out
