import Patchelf.Elf.PathVersionNeeds
open Patchelf Elf ClassView PathVersionNeeds

def compareCell (src : ByteArray) : Except String String := do
  let some s ← pathNameSource src | throw "source"
  let some (_,roles) := s.worlds[0]? | throw "no world"
  let some r := roles[0]? | throw "no role"
  let some (_,_,i) := r.uses[0]? | throw "no used symbol"
  let syms ← importCoordinate r 6
  let vers ← importCoordinate r 0x6ffffff0
  let f := s.view.format
  let read := s.view.runtimeBytes (some r.layers) src
  let data ← read (syms+i*f.symbol.size) f.symbol.size
  let names := r.symbols.foldl (fun acc ns => if acc.size < ns.size then ns else acc) #[]
  let slots := slotMap (← PathVersionNeeds.role src s.view r)
  let version := fun (_ : Unit) => read (versionAddress vers i) 2
  let changed := data.set! (data.size-1) (data[data.size-1]! ^^^ 1)
  let before ← imported f names slots i data version
  let after ← imported f names slots i changed version
  unless data != changed && before == after && before.2.retainedCell.isNone do throw "field affected import"
  return s!"ordinal {i}, distinct {data.size}-byte records, same imported meaning"

def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "SOURCE")
  IO.println (← IO.ofExcept (compareCell (← IO.FS.readBinFile source)))

#print axioms compareCell
#print axioms main
