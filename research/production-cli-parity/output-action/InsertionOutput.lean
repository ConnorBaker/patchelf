import Output
import Insertion
import Patchelf.Main

namespace Patchelf.Research.OutputAction
open Elf CLI ProductionInsertion

theorem dispatch (s dest : String)
    (route : cmdRoot.applyExtensions.subCmds.any (·.meta.name == "--set-rpath") = false) :
    main ["--set-rpath", s, "--output", dest, "input.elf"] =
      runFlags ["--set-rpath", s, "--output", dest, "input.elf"] := by
  simp [main, route]
  rfl

theorem parse_insertion_output (s dest : String)
    (literal : s.startsWith "@" = false) (literalDest : dest.startsWith "@" = false) :
    parseFlagArgs ["--set-rpath", s, "--output", dest, "input.elf"] {} =
      pure (.files (request s (some dest) #["input.elf"])) :=
  parse_one_file _ _ literal literalDest

theorem insert_to_destination (src dst : ByteArray) (s dest : String) (files : Array String)
    (opts : Options) (path : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁) (chosen : opts.outputPath = some ⟨dest⟩)
    (v : ClassView.View) (refs : Array (Nat × ByteArray)) (wire : ClassView.view src = .ok v)
    (observed : v.dynamicStrings src = .ok refs)
    (absent : refs.any (fun (t,_) => t == 15 || t == 29) = false)
    (inserted : ClassView.insertPath src s.toUTF8 opts.forceRpath none (opts.pageSize.getD 4096) false = .ok dst)
    (parsed : (parse src).isOk = true) (valid : (validateBytes dst).isOk = true) :
    flagFile (request s (some dest) files) opts path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"; writeOutput ⟨dest⟩ dst) w₁ := by
  rw [public_insertion src dst s (some dest) files opts path w₀ w₁ read v refs wire observed absent inserted parsed valid,
    publish_explicit _ opts path src dst (dest := dest) rfl chosen]

end Patchelf.Research.OutputAction
