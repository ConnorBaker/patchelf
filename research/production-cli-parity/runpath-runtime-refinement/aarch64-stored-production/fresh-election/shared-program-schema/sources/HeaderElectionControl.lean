import Patchelf.CLI
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
 def main (args : List String) : IO Unit := do
  let [input,publicOutput,mutant,text] := args | throw (IO.userError "INPUT PUBLIC MUTANT TEXT")
  let src ← IO.FS.readBinFile input
  let parsed ← IO.ofExcept ((parse src).mapError reprStr)
  let before := parsed.elf
  let typed ← IO.ofExcept ((Adapter.ofElfFile before).mapError reprStr)
  let ⟨present⟩ ← IO.ofExcept (if h : typed.dynamic.isSome then .ok (PLift.up h) else .error "no dynamic")
  let edited := Adapter.toElfFile before (replacePathBytes src before typed false text.toUTF8 present none)
  let placed := (PoolGrowth.extend? before edited).getD edited
  let normalized := prepLayoutForEncodeWith none (syncDtStrszInFile placed) (lostMappings before placed)
    (fun target => syncDtAddrTagsInFile target (placedAddress before target))
  let good := encodeBody normalized
  let published ← IO.FS.readBinFile publicOutput
  let parts := FileTrailer.split src before
  let restored ← IO.ofExcept (FileTrailer.restore src before parts good)
  IO.println s!"encodedBody={good.size} published={published.size} sourceBody={parts.body.size} prefixMatches={published.extract 0 good.size == good} trailerRestoreMatches={restored == published}"
  unless restored == published do throw (IO.userError "different actual finalization")
  let bad := encodeBody {normalized with header := {normalized.header with phnum := 0}}
  let span : Span := ⟨normalized.header.phoff.val,normalized.phdrs.size*Layout.phdrSize⟩
  unless span.bytes good == span.bytes bad do throw (IO.userError "PHT rows changed")
  IO.FS.writeBinFile mutant bad
  let v ← IO.ofExcept (view good)
  let b ← IO.ofExcept (view bad)
  IO.println s!"good.actualSegments={v.segments.size} bad.actualSegments={b.segments.size} physicalRows={normalized.phdrs.size}"
  IO.println s!"headerCountCoherent={normalized.header.phnum.toNat == normalized.phdrs.size} badHeaderCount=0 samePHT=true"
  for (label,bytes) in [("normal",good),("count0",bad)] do
    match StoredRunpath.read bytes with
    | .ok (r,_) => IO.println s!"{label}.freshRead.ok names={r.names.size} rows={r.rows.length}"
    | .error e => IO.println s!"{label}.freshRead.error={e}"
