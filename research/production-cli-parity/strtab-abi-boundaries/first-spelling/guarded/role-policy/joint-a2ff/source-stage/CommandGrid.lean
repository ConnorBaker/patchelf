import CommandCertificate
open FirstStage Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    for m in [false,true] do
      for p in [ByteArray.mk #[255],⟨#[47]⟩,⟨#[0]⟩,⟨#[]⟩,⟨Array.replicate 16 120⟩] do
        let start := (certificate (setOpts m "dest") b p).isOk
        let end_ := match command m "dest" b p with | .ok _ => "yes" | .error why => why
        IO.println s!"{file} mode={pathCode m} first={p[0]?} n={p.size} handler={start} ordinary={end_}"
