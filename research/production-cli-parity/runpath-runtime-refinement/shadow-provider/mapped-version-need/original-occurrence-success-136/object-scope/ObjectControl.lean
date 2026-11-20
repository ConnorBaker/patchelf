import RoleSymbolProjection
open Patchelf.Elf ClassView StoredNeeded MappedVersym NeededRoleRows VersionWord.Joint
def inspect (src : ByteArray) (write : Bool) : Except String ((List (Nat × List UInt8)) × Bool) := do
  let v ← view src
  let some ls := v.i386Pages src | throw "expected i386"
  let ws := if write then [(Span.mk 21924 4,encode v.format 4 42)] else []
  let m ← mapped v src ws ls 52
  let actual ← observeRows v (emit src ws) ls m.root m.rows m.pool
  return (actual.objects.toList.map (fun (s,bytes) => (s.pos,bytes.data.toList)),(projectSymbol m).isOk)
def main (args : List String) : IO Unit := do
  for file in args do
    let bs ← IO.FS.readBinFile file
    for b in [false,true] do IO.println (repr (inspect bs b))
