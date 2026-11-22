import ClassNormal
open Patchelf Elf ClassView CLI Moved.Publication
def inspect (file : String) (raw src : ByteArray) : IO Unit := do
  let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let p := FileTrailer.split src pe.elf
  let populated := p.holes.filter (FileTrailer.hasData src)
  let result := normal src raw
  let failure := match result with | .ok _ => "success" | .error why => why
  IO.println s!"{file}: size={src.size} whole={p.body == src} populated={populated.size} stored={(storedMode? src raw pe.elf true).isSome} qualifier={failure}"
def main (args : List String) : IO Unit := do
  let [file,what] := args | throw (IO.userError "SOURCE MODE")
  let src ← IO.FS.readBinFile file
  if what=="43" then
    let raw := "$ORIGIN/../lib".toUTF8
    inspect "marked" raw src
    inspect "trailer" raw (src++"example-payload-trailer".toUTF8)
  else
    let pe ← IO.ofExcept ((parse src).mapError parseErrorMessage)
    let holes := (FileTrailer.split src pe.elf).holes
    for h in holes do
      for atOff in [h.start,h.stop-1] do
        let m := src.set! atOff 171
        inspect s!"{h.start}:{h.stop} mark={atOff}" "Z".toUTF8 m
        inspect s!"{h.start}:{h.stop} mark={atOff}+trailer" "Z".toUTF8 (m++"example-payload-trailer".toUTF8)
