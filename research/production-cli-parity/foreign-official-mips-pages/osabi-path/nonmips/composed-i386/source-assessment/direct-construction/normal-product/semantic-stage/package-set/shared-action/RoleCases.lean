import GroupedConstruction
import Compatibility
open Patchelf Elf ClassView I386Construction

private def controls : IO Unit := do
  let src ← IO.FS.readBinFile "../source.elf"
  let raw := "$ORIGIN/libs".toUTF8
  let read := fun (b : ByteArray) => do (← view b).stringRoles b pathStringTag
  let orig ← IO.ofExcept (read src)
  for (file,expected) in [("actual-main.elf",true),("upstream.elf",true),("different-mode.elf",false)] do
    let out ← IO.FS.readBinFile ("../"++file)
    let after ← IO.ofExcept (read out)
    let ok := (checkPathRoleRequest orig after (some (29,raw)) []).isOk
    unless ok==expected do throw (IO.userError file)
    IO.println s!"{file} {after.map (fun a => a.toList.map Prod.fst)} accepts={ok}"
  let a := "A".toUTF8
  let b := "B".toUTF8
  let c := "C".toUTF8
  let z := ByteArray.empty
  let wanted := some (29,ByteArray.mk #[0,120])
  let old : StringRefs := #[(1,a),(14,a),(1,b),(15,a)]
  let fresh : StringRefs := #[(29,z),(1,b),(14,a),(1,c)]
  let names := [(a,c),(b,c),(a,b)]
  let checks : List (String × Bool × Bool) := [
    ("duplicate-role", (checkPathRoleRequest [old,old] [fresh,fresh] wanted names).isOk,true),
    ("missing-role",(checkPathRoleRequest [old,old] [fresh] wanted names).isOk,false),
    ("simultaneous-last-wins",(checkPathRoleRequest [old] [fresh] wanted names).isOk,true),
    ("nonpath-relative-order",(checkPathRoleRequest [old] [#[(1,c),(14,a),(1,b),(29,z)]] wanted names).isOk,false),
    ("absent-plus-empty",(checkPathRoleRequest [#[]] [#[]] (some (29,z)) []).isOk,true),
    ("present-plus-empty",(checkPathRoleRequest [#[(15,a)]] [#[(29,z)]] (some (29,z)) []).isOk,true),
    ("leading-nul-counted",(checkPathRoleRequest [#[]] [#[(29,z)]] wanted []).isOk,true),
    ("leading-nul-requires-presence",(checkPathRoleRequest [#[]] [#[]] wanted []).isOk,false),
    ("remove-all-paths",(checkPathRoleRequest [old] [#[(1,b),(14,a),(1,c)]] none names).isOk,true)]
  for (label,ok,expected) in checks do
    unless ok==expected do throw (IO.userError label)
    IO.println s!"{label} accepts={ok}"
  for file in ["source.elf","200-200-200","208-240-200"] do
    let sourcePath := "../"++file
    let src ← IO.FS.readBinFile sourcePath
    for linux in [false,true] do for force in [false,true] do
      let result ← IO.ofExcept (mainCommand src "$ORIGIN/libs" linux force)
      for order in [false,true] do
        let dest := "../checked-main-output"
        let code ← _root_.main (GroupDispatch.command order "$ORIGIN/libs" (if linux then "Linux" else "SYSV") dest sourcePath force)
        unless code==0 && (← IO.FS.readBinFile dest)==result.val do throw (IO.userError "Main bytes")
      IO.println s!"Main {file} linux={linux} force={force} both orders size={result.val.size}"

#eval controls
