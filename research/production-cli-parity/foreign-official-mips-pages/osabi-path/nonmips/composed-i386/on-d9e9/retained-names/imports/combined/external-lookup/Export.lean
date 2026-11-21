import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI

/-- Exact common-pool condition from 0ac, evaluated on its two elected roles. -/
def pools (src : ByteArray) : Except String (List ByteArray) := do
  let v ← view src
  let some layers := v.i386Pages src | throw "missing i386 string mapping"
  (← v.i386ProgramRoles src layers).mapM fun origin => do
    return (← v.mappedStringTable src layers origin).2.2

/-- Inspect one GNU-hash candidate on these two unversioned ELF32 fixture DSOs.
    The loader itself decides the actual external lookup in the guest controls. -/
def evidence (src key : ByteArray) (payloadLen : Nat) : Except String (List String) := do
  let v ← view src
  let some pages := v.i386Pages src | throw "not i386"
  (← v.i386ProgramRoles src pages).mapM fun origin => do
    let (dyn,_,pool) ← v.mappedStringTable src pages origin
    let coord := fun tag => dynamicValue dyn tag "ambiguous" "missing"
    let va ← coord 0x6ffffef5
    let sym ← coord 6
    let strings ← coord 5
    let stride ← coord 11
    let read := v.runtimeBytes (some pages) src
    let b ← read va 28
    let at32 := fun pos => v.format.read b pos 4
    need (at32 0==1 && at32 8==1 && stride==16) "requires one bucket and bloom word"
    let h := (gnuHash key).toNat
    let ordinal := at32 20
    need (ordinal==at32 4 && ordinal != 0) "requires one candidate"
    let chain := at32 24
    need (chain%2==1 && (chain/2==h/2)) "chain does not select query"
    let bits := at32 16
    need (bits.testBit (h%32) && bits.testBit ((h >>> at32 12)%32)) "bloom rejects query"
    let cell ← read (sym+stride*ordinal) stride
    let field := v.format.field cell v.format.symbol 0
    let idx := field .name
    let some name := (StringTable.mk pool).lookup idx | throw "unreadable candidate name"
    let value := field .value
    let pos ← v.runtimeOrigin (some pages) src value payloadLen
    let bytes ← read value payloadLen
    return s!"origin={origin} hashVA={va} bloom={bits} ordinal={ordinal} hashChain={chain} symVA={sym} strVA={strings} idx={idx} name={String.fromUTF8! name} info={field .info} other={field .flags} shndx={field .link} VA={value} file={pos.pos} bytes={repr bytes.data.toList}"

def main (argv : List String) : IO Unit := do
  let [old,current,q,n] := argv | throw (IO.userError "expected old/current/query/length")
  let before ← IO.FS.readBinFile old; let after ← IO.FS.readBinFile current
  let staged ← IO.ofExcept (setClassOsAbi (← IO.ofExcept (view before)) before 3)
  let imports ← IO.ofExcept (i386Imports before)
  let finalImports ← IO.ofExcept (i386Imports after)
  let a ← IO.ofExcept (pools before); let s ← IO.ofExcept (pools staged); let b ← IO.ofExcept (pools after)
  IO.println s!"local-use-counts={repr (imports.map fun (_,uses) => uses.elim Array.size Array.size)} imports-equal={imports==finalImports} stage-pools={a==s} final-pools={a==b}"
  for buf in [before,staged,after] do
    IO.println (repr (← IO.ofExcept (evidence buf q.toUTF8 n.toNat!)))
