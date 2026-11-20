import Lake
open System Lake DSL

package patchelf
require Cli from git "https://github.com/leanprover/lean4-cli.git" @ "7802da0"

@[default_target] lean_lib Patchelf
@[default_target] lean_exe patchelf where
  root := `Patchelf.Main
  moreLeancArgs := #["-Dlean_setup_args=patchelf_setup_args"]

target posix.o pkg : FilePath := do
  let source ← inputTextFile (pkg.dir / "ffi" / "posix.c")
  buildO (pkg.buildDir / "c" / "posix.o") source
    #["-I", (← getLeanIncludeDir).toString] #["-fPIC"] "cc" getLeanTrace

extern_lib libpatchelf_posix pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "patchelf_posix") #[← posix.o.fetch]
