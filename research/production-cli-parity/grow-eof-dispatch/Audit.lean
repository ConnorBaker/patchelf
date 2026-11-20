import Lean
import Patchelf.Elf.GrowEOF

open Lean Patchelf.Elf in
run_cmd do
  let hidden := (← getEnv).constants.toList.map Prod.fst
    |>.filter (fun n => n.toString.endsWith ".growEOFWith_output")
  unless hidden.length == 1 do throwError "expected one private output eliminator, found {hidden}"
  let declarations := hidden ++ [
    ``growEOFWith_produces_spliceRegionsDisjoint, ``growEOFWith_preserves_valid,
    ``growEOFWith_preserves_loadable, ``growEOFWith_dynstr, ``growEOFWith_dynamic,
    ``growEOFWith_sections_size, ``growEOFWith_header_ident, ``growEOFWith_header_entry,
    ``growEOFWith_sections_map_content]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all ([``propext, ``Quot.sound, ``Classical.choice].contains ·) do
      throwError "unexpected axioms {name}: {axioms}"
    logInfo m!"{name}: {axioms}"
