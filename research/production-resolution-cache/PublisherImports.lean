import Lean
import Editor.ResolutionNote

open Lean Elab Command

/-- The selected import closure already contains the other dependencies of both modules. -/
private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some i := env.getModuleIdxFor? n | return
  let mod := env.header.moduleNames[i.toNat]!
  unless mod == `Editor.Dynamic || mod == `Editor.ResolutionNote do return
  let some info := env.find? n | return
  modify (·.insert n)
  for dep in info.getUsedConstantsAsSet do visit env dep

/- Run from the selected theory directory. Overlapping source ranges count once.
    The compiler also shares generated match functions that carry no source range. -/
run_cmd
  let env := (← getEnv).setExporting false
  for root in [``Editor.Dynamic.freshPlace,``Editor.Dynamic.memorySupport,``Editor.ResolutionNote.publish] do
    let names := ((visit env root).run {}).2
    for (mod,path) in [(`Editor.Dynamic,"../editor/Editor/Dynamic.lean"),
                       (`Editor.ResolutionNote,"../editor/Editor/ResolutionNote.lean")] do
      let mut rows : Std.HashSet Nat := {}
      let mut unranged := 0
      for n in names do
        let some i := env.getModuleIdxFor? n | continue
        unless env.header.moduleNames[i.toNat]! == mod do continue
        let some r ← findDeclarationRanges? n | unranged := unranged+1; continue
        for l in [r.range.pos.line:r.range.endPos.line+1] do rows := rows.insert l
      let lines := (← IO.FS.readFile path).splitOn "\n" |>.toArray
      let bytes := rows.fold (fun count i => count + lines[i-1]!.toUTF8.size + 1) 0
      logInfo s!"{root} in {mod}: {rows.size} source lines, {bytes} bytes, {unranged} declarations without source ranges"
