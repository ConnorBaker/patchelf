import Lake
open Lake DSL System

package elf_editor where
  version := v!"0.1.0"
  moreLeancArgs := #["-Dlean_run_main=editor_run_bytes"]

target output.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "Editor" / "output.cpp")
  buildO (pkg.buildDir / "c" / "output.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-fPIC"] "c++" getLeanTrace

lean_lib Editor where
  globs := #[.submodules `Editor, .one `Main]
  moreLinkObjs := #[output.o]

lean_lib ElfTheoryModules where
  srcDir := "../theory"
  globs := #[.one `ElfTheory, .submodules `ElfTheory]

@[default_target] lean_exe patchelf where
  root := `Main
