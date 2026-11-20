import SourceCertificate
open FirstStage Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView
def main (files : List String) : IO Unit := do
  for file in files do
    let b ← IO.FS.readBinFile file
    let .ok parsed := parse b | throw (IO.userError "source parser")
    for mode in [false,true] do
      for path in [ByteArray.mk #[255], ⟨#[0]⟩, ⟨#[]⟩, ⟨Array.replicate 16 120⟩] do
        let opts : Options := {forceRpath := mode}
        let qualified := match certificate opts b path with
          | .ok _ => "yes" | .error why => why
        let result := match replacePathRowsBytes opts b parsed.elf path with
          | .ok (.bytes out) => if (firstPathMeaning out (some (pathCode mode,path))).toOption == some (false,#[]) then "section" else "different"
          | _ => "refused"
        IO.println s!"{file} mode={pathCode mode} first={path[0]?} length={path.size} certified={qualified} independentHandler={result}"
