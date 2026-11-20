import CanonicalSource
import OldQualify
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI OriginalComparison

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "INPUT")
  let src ← IO.FS.readBinFile input
  let parsed ← IO.ofExcept ((parse src).mapError reprStr)
  let text := "$ORIGIN/providers".toUTF8
  let plan ← IO.ofExcept (qualify {forceRpath:=true} src text parsed.elf)
  let onlyTags := plan.words.filter (fun w => w.1.len == 8)
  let area : Span := ⟨plan.st.offset.val,plan.st.encodedSize⟩
  let endAt := plan.row.value.toNat + plan.slot.span.len
  let suffix : Span := ⟨area.pos+endAt,area.len-endAt⟩
  let some before ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no original role")
  let some after ← IO.ofExcept (pathNameSource (emit src onlyTags)) | throw (IO.userError "no role")
  let goal := MappedPathSet.normalize after.meaning == MappedPathSet.setMeaning before.meaning text true
  let observed := MappedPathSet.check src before text true (emit src onlyTags)
  IO.println (repr (onlyTags.length,decide (Licensed src onlyTags [suffix]),
    MappedPathSet.hasRequestRole after text,goal,match observed with | .ok _ => "ok" | .error e => e))
