import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
abbrev Names := Array (Nat × ByteArray)
def anchoredNames (v : View) (src : ByteArray) (ls : List LoadPages) (q : Span) : Except String Names := do
  let rows ← v.activeRuntimeRows src q.pos q.len (some ls)
  let (_,pool) ← v.mappedPool src ls rows
  refStrings pool rows (· == 1)
/-- Elect an original ET_EXEC observation from agreed declarations; compare actual names independently. -/
def original (src : ByteArray) : Except String (Span × Names × List Nat) := do
  let v ← view src
  need (v.objType==2 && v.linuxI386 src) "requires i386 Linux ET_EXEC"
  let some ls := v.i386Pages src | throw "missing ordered pages"
  let d ← v.section src ".dynamic"
  need (d.kind==6) "wrong section type"
  let q : Span := ⟨d.addr,d.file.len⟩
  let origins ← v.i386ProgramRoles src ls
  need (!origins.isEmpty && origins.all fun origin => v.dynamicExtents src origin == #[q]) "independent DYNAMIC extents differ"
  let read ← anchoredNames v src ls q
  let declared ← v.dynamicStrings src (· == 1)
  need (declared == read) "named and runtime dependency names differ"
  return (q,read,origins)
#eval show IO Unit from do
  for f in ["client","stripped"] do
    let src ← IO.FS.readBinFile f
    let (anchor,prior,origins) ← IO.ofExcept (original src)
    let out ← IO.FS.readBinFile (f++".out")
    let v ← IO.ofExcept (view out)
    let some ls := v.i386Pages out | throw (IO.userError "pages")
    let fixed ← IO.ofExcept (anchoredNames v out ls anchor)
    let (fresh,current,_) ← IO.ofExcept (original out)
    IO.println s!"{f} VA/extent={anchor.pos}/{anchor.len} roles={origins} freshVA={fresh.pos} fixed-still-original={fixed==prior} fresh-requested={current==addedDynamicStrings ["libfoo.so".toUTF8] prior} fixed-requested={fixed==current}"
