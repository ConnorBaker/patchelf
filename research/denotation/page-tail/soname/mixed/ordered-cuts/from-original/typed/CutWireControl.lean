import VerifiedCut
open Patchelf Elf Encoder
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let raw := "$ORIGIN/../lib/long-directory-name".toUTF8
  let .ok ⟨c,_⟩ := VerifiedCut.qualify src raw | throw (IO.userError "source disqualified")
  let body := encodeBody c.image
  let .ok e := parseImage body | throw (IO.userError "encoded header")
  let some i := e.findIdxByName ".text".toUTF8 | throw (IO.userError "missing text")
  let pos := e.header.shoff.val+i*64+24
  let bits := Writer.writeU64 e.header.shoff.val.toUInt64
  let touched := splice body pos bits
  let .ok damaged := parseImage touched | throw (IO.userError "changed file no longer parses")
  let result := (validateBytes touched).mapError (·.message)
  IO.println s!"raw={raw.size} elected={c.cut} original-bytes-valid={(validateBytes body).isOk} table-offset={e.header.shoff.val} text-section={i} sh_offset-word={pos} damaged-IsValid={decide damaged.IsValid} damaged-default-wire={repr result}"
  unless (validateBytes body).isOk && decide damaged.IsValid && !result.isOk do
    throw (IO.userError "expected wire distinction")
