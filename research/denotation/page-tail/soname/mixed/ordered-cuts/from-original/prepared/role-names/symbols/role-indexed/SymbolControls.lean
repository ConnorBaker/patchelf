import SymbolRoles
import ImageVersion
open Patchelf Elf ClassView OrdinaryNames StoredNeeded
private def verify (f : Format) (idx : Nat) (original : Option ByteArray) (pool : ByteArray) : Bool :=
  let table := ByteArray.mk (Array.replicate f.symbol.size 0)
  let t := table.set! 0 idx.toUInt8
  (tableNames #[original] f t pool).isOk
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "FILE")
  let .ok v := view (← IO.FS.readBinFile file) | throw (IO.userError "view")
  let p := "pre/live\x00\x00".toUTF8
  let cs := [(0,none,true),(9,some ByteArray.empty,true),(9,none,false),(0,some ByteArray.empty,false),
    (4,some "live".toUTF8,true),(3,some "live".toUTF8,false),(10,some ByteArray.empty,false)]
  for (i,n,expected) in cs do
    unless verify v.format i n p == expected do throw (IO.userError "symbol name")
  let provider := "p".toUTF8
  let ver := "v".toUTF8
  let mk := fun h k => PathVersionNeeds.demand provider (1,[(h,k,2,(ver,ver))])
  unless mk 17 2 != mk 18 2 && mk 17 2 != mk 17 3 do throw (IO.userError "version demands")
  IO.println "seven symbol index/absence/window decisions and two distinct version demands"
