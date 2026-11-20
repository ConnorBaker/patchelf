import CommandSource
open Patchelf.Elf ClassView Patchelf.Research.RawNeededCommand

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for (label,text) in [("FF",ByteArray.mk #[108,105,98,255,46,115,111]),
        ("UTF8",ByteArray.mk #[108,105,98,239,191,189,46,115,111]),("empty",ByteArray.empty)] do
      match qualifyAdd src text with
      | .error e => throw <| IO.userError s!"add {label}: {e}"
      | .ok s =>
        let _actual := add_reached s
        IO.println s!"ADD SOURCE {label} bytes={src.size}"
      if label != "empty" then
        match qualifyRemove src text with
        | .error e => throw <| IO.userError s!"remove {label}: {e}"
        | .ok s =>
          let _actual := remove_reached s
          IO.println s!"REMOVE SOURCE {label} bytes={src.size}"
    for text in [ByteArray.mk #[108,105,98,255,46,115,111,0,65],
        ByteArray.mk #[108,105,98,255,46,115,111,0,66],
        ByteArray.mk #[108,105,98,239,191,189,46,115,111,0,65]] do
      match prepared : planNeededRemoval src [text] false with
      | .error e => throw <| IO.userError e
      | .ok plan =>
        if unchanged : (keptDynamicStrings [text] false plan.before == plan.before) = true then
          match qualifyAdd src {} with
          | .error e => throw <| IO.userError e
          | .ok profile =>
            let _actual := remove_noop_reached (src:=src) (text:=text) (plan:=plan)
              (prepared:=prepared) (unchanged:=unchanged)
              (foreign:=profile.foreign) (machine:=profile.machine)
            IO.println s!"NOOP SOURCE counted={text.size}"
        else throw <| IO.userError "counted removal unexpectedly matched"
