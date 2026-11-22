import Patchelf.Elf.StoredNeeded
import Lean.Data.Json
open Patchelf Elf ClassView StoredNeeded Lean

def spanJson (w : Span) : Json := toJson [w.pos,w.len]

def inspect (src : ByteArray) : Json :=
  match (requirements src.size).run src with
  | .error why => Json.mkObj [("error",toJson why)]
  | .ok (((f,sites),v),ss) =>
    let sites := sites.map fun s => Json.mkObj
      [("word",spanJson s.word),("version",toJson s.version),
       ("runtime",toJson (s.runtime.bytes.data.map UInt8.toNat)),("linked",toJson (s.linked.bytes.data.map UInt8.toNat)),
       ("read",toJson (repr (decode f s (s.word.bytes src))).pretty)]
    Json.mkObj [("sites",Json.arr sites.toArray),("versions",toJson (repr v).pretty),
      ("trace",toJson (ss.map spanJson))]

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    IO.println (inspect src).compress
