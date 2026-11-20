import Ordinary
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet Patchelf.CLI ChangedRole
def main (args : List String) : IO Unit := do
  for src in args do
    let b ← IO.FS.readBinFile src
    for mode in [false,true] do
      for path in ["/".toUTF8,ByteArray.mk #[255],ByteArray.mk #[64],ByteArray.mk #[0],ByteArray.empty, ByteArray.mk (Array.replicate 16 120)] do
        let opts : Options := { forceRpath := mode }
        let cert := match ordinary opts b path with | .ok _ => "yes" | .error e => e
        let actual : Except String (Bool × Option (Array PathStrings)) := do
          let p ← (parse b).mapError (fun _ => "parse")
          let s ← pathNameSource b
          let out ← chooseSet b s path mode (candidate opts b path p)
          return (out != b,((← pathNameRoles out).map PathNameMeaning.linked))
        IO.println s!"{src} {mode} {path.data} original={cert} chosen={repr actual}"
