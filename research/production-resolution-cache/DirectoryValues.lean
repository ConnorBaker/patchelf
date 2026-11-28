import ElfTheory.CacheBuild

open Editor Editor.Header Editor.ResolutionNote ElfTheory

/-- Every field returned by the existing directory interpretation, including the row's own location. -/
private def value (s : Entry) :=
  [s.base,s.kind,s.file.pos,s.file.len,s.va,s.extent,s.info,s.alignment,s.nameIndex]

private def directories (b : ByteArray) := do
  let ((_,ps),(_,ss)) ← readDirectory b
  return (ps.map value,ss.map value)

private def verify (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

private def comment (b : ByteArray) := Section.namedEntry b ".comment".toUTF8

private def build (b desc : ByteArray) := (CacheBuild.first b desc).map Subtype.val

def main (args : List String) : IO Unit := do
  let [input,ref,variant,outVariant] := args | throw (IO.userError "original, built, output original variant, output built variant")
  let b ← IO.FS.readBinFile input
  let recorded ← IO.FS.readBinFile ref
  let f := format b
  let c ← IO.ofExcept (comment b)
  let readFlag := fun (b : ByteArray) (s : Entry) => f.read b (s.base+8) f.width
  let before ← IO.ofExcept (readFlag b c)
  verify (before == 0x30) "expected mergeable strings"
  let b' := emit b [f.putWord c.base 8 (before-0x20)]
  let openDir := fun b => IO.ofExcept (directories b)
  verify ((← openDir b) == (← openDir b')) "changing .comment SHF_STRINGS affected an interpreted row"
  let some names ← IO.ofExcept (CacheBuild.names b) | throw (IO.userError "missing search input")
  let desc ← IO.ofExcept (ResolutionSearch.resolve (m:=Id) (fun _ => true) (fun _ => false) names)
  let some out := build b desc | throw (IO.userError "first BUILD refused the original")
  let some out' := build b' desc | throw (IO.userError "first BUILD refused the changed flags")
  verify (out == recorded && (← openDir out) == (← openDir out')) "built original or changed row readings differ"
  let c1 ← IO.ofExcept (comment out)
  let c2 ← IO.ofExcept (comment out')
  verify (c1.base == c2.base && c1.base == c.base+2616 &&
    (← IO.ofExcept (readFlag out c1)) == before && (← IO.ofExcept (readFlag out' c2)) == before-0x20) "raw flag lost at the new section ordinal"
  let overlap := fun pos => emit b [(c.base+4,f.encode 7 4),f.putWord c.base (f.rowOffset false) pos,f.putWord c.base (f.rowSize false) 8]
  verify ((build (overlap 24) desc).isSome && (build (overlap 40) desc).isNone) "wrong decision for original header readers"
  IO.FS.writeBinFile variant b'
  IO.FS.writeBinFile outVariant out'
  IO.println s!".comment raw flags {before}/{before-0x20} survive the +2616 copy; every decoded original and output row matches; e_entry retained, e_shoff vetoed"
