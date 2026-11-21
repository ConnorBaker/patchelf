import GroupFile
open Patchelf Elf ClassView StoredNeeded
namespace OsAbiCheck
private def tests : IO Unit := do
  let dir := (← IO.getEnv "GROUP_CASE_DIR").getD "."
  IO.FS.createDirAll (dir++"/outputs")
  for name in ["free","split","at7","at8"] do
    let original ← IO.FS.readBinFile (dir++"/"++name)
    let src := original.set! 7 9
    for code in ([0,3] : List UInt8) do
      for force in [false,true] do
        match verifiedFile src "/nonexistent".toUTF8 force code with
        | .error why => IO.println s!"{name}/{code}/{force}: refused {why}"
        | .ok r =>
          IO.FS.writeBinFile s!"{dir}/outputs/{name}-{code}-{force}" r.val
          IO.println s!"{name}/{code}/{force}: ok {r.val.size}"
#eval tests
end OsAbiCheck
