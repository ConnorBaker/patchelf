import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf ClassView PathVersionNeeds

def display : VersionReference.Binding → String
  | .imported r => s!"{String.fromUTF8? r.provider}:{String.fromUTF8? r.names.1}"
  | .exact i _ => s!"exact({i})"

def main (args : List String) : IO Unit := do
  let [source,clean] := args | throw (IO.userError "source cache-free")
  let src ← IO.FS.readBinFile source
  let dst ← IO.FS.readBinFile clean
  let some a ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original roles")
  let some b ← IO.ofExcept (pathNameSource dst) | throw (IO.userError "missing target roles")
  let old ← IO.ofExcept (atSource src a)
  let fresh ← IO.ofExcept (atSource dst b)
  let x ← IO.ofExcept (importsAt src a old)
  let y ← IO.ofExcept (importsAt dst b fresh)
  IO.println s!"linked={old.1.length},{fresh.1.length}; worlds={old.2.length},{fresh.2.length}; declarationEq={old==fresh}; importsEq={x==y}"
  for ((pg,rs),(_,ts)) in x.zip y do
    for (left,right) in rs.zip ts do
      for ((_,_,i,a),(_,_,j,b)) in left.toList.zip right.toList do
        if !(a == b) then
          IO.println s!"page={pg} ordinal={i},{j} name={String.fromUTF8? a.name} info={a.info},{b.info} hidden={a.high},{b.high} binding={display a.binding},{display b.binding}"
          return
