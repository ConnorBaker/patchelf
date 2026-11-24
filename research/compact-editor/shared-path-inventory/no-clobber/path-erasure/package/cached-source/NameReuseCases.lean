import Editor.ResolutionNote
open Editor Header ResolutionNote

private def resource (src out : ByteArray) : Except String Unit := do
  let (original,pool) ← Section.scope src
  let (final,backing) ← Section.scope out
  let some last := final.back? | throw "missing final section"
  let some stored := StringPool.stored pool sectionName | throw "no reusable original name"
  let pre := pool.extract 0 stored.val
  let old := original[1:].toList.map (·.nameIndex)
  unless stored.val == 253 && pool.size == 273 && backing == pool && pool == pre ++ sectionName.push 0 &&
      final[1:].toList.dropLast.map (·.nameIndex) == old && last.nameIndex == stored.val &&
      old.all (fun i => (StringPool.lookup pre i).toOption.any (· != sectionName) &&
        (StringPool.lookup pre i).toOption == (StringPool.lookup pool i).toOption) do
    throw "historical preceding-name or allocation premise differs"
  unless (← Section.named? src sectionName).isNone &&
      (← Section.named? out sectionName).any (fun n => n.base == last.base) do
    throw "named owner differs on the actual files"

/-- Change only one original sh_name. All original and generated coordinates come from their own table. -/
private def renamed (src : ByteArray) (index : Nat) : Except String ByteArray := do
  let e ← Section.namedEntry src ".comment".toUTF8
  return emit src [(e.base,(format src).encode index 4)]

#eval show IO Unit from do
  let src ← IO.FS.readBinFile (← IO.getEnv "SHRUNK").get!
  let published ← IO.FS.readBinFile (← IO.getEnv "REBUILT").get!
  IO.ofExcept (resource src published)
  let some (some desc) := (← IO.ofExcept (inspect published)).named | throw (IO.userError "published descriptor")
  let exact ← IO.ofExcept (publish src desc)
  unless exact == published do throw (IO.userError "published file differs")
  let suffix ← IO.ofExcept (renamed src 254)
  let (old,pool) ← IO.ofExcept (Section.scope suffix)
  let pre := pool.extract 0 253
  unless old[1:].toList.any (fun e => (StringPool.lookup pre e.nameIndex).toOption.isNone) &&
      (← IO.ofExcept (Section.named? suffix sectionName)).isNone do throw (IO.userError "suffix withdrawal")
  let s ← IO.ofExcept (publish suffix desc)
  let some last := (← IO.ofExcept (Section.scope s)).1.back? | throw (IO.userError "final section")
  unless (← IO.ofExcept (Section.named? s sectionName)).any (fun e => e.base == last.base) &&
      (← IO.ofExcept (inspect s)) == ⟨some (some desc),[desc]⟩ do throw (IO.userError "suffix public readings")
  let earlier ← IO.ofExcept (renamed src 253)
  let first ← IO.ofExcept (Section.namedEntry src ".comment".toUTF8)
  unless (← IO.ofExcept (Section.named? earlier sectionName)).any (fun e => e.base == first.base) do
    throw (IO.userError "earlier homonym was skipped")
  match publish earlier desc with
  | .error reason => unless reason == stale do throw (IO.userError reason)
  | .ok _ => throw (IO.userError "earlier homonym was published")
  IO.println "original: 29 prefix names, stored index 253, exact public file"
  IO.println "index 254: prefix lookup failed, public file has agreeing named and runtime descriptors"
  IO.println "index 253: earlier homonym elected, BUILD refused as stale"
