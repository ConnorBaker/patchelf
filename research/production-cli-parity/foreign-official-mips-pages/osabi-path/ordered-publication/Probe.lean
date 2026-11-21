import Patchelf.CLI.Flags
open Patchelf CLI Elf ClassView
-- The grouped check is the exact contiguous four-tag block in mipsOsAbiPath,
-- with its already-obtained source and output views.
def groupRead (input out name : ByteArray) (tag : Nat) : Except String Unit := do
  let before ← view input
  let after ← view out
  let linked ← before.dynamicStrings input
  let original ← before.mipsRoles input false
  let one := fun (rs : Array (Nat × ByteArray)) => rs.countP (ClassView.pathTag ·.1) == 1
  ClassView.need (one linked && original.all (fun (_,rs) => rs.all (fun (_,refs) => one refs)))
    "expected one path per MIPS dynamic table"
  ClassView.need ((← after.dynamicStrings out) == ClassView.setPathRefs tag (some name) linked)
    "OS ABI and path edit changes the linked MIPS names"
  let final ← after.mipsRoles out false
  let target := original.map fun (page,roles) =>
    (page,roles.map fun (debug,refs) => (debug,ClassView.setPathRefs tag (some name) refs))
  ClassView.need (target == final) "OS ABI and path edit changes mapped MIPS roles"
def runProbe : IO Unit := do
 let some dir ← IO.getEnv "PROBE_INPUT" | throw (IO.userError "PROBE_INPUT")
 for (a,b,text,tag) in [("base","base","/nonexistent",15),("dup","bad-link","/nonexistent",15),
     ("base","bad-debug","/nonexistent",29),("base","retag","/nonexistent",29),
     ("interleaved","interleaved-retag","/nonexistent",29),("interleaved","misordered","/nonexistent",29),
     ("base","replace","libfoo.so",15),("base","replace","different",15)] do
  let input ← IO.FS.readBinFile (dir++"/"++a)
  let out ← IO.FS.readBinFile (dir++"/"++b)
  IO.println s!"{a} {b} {text} {tag} | {repr (mipsModePublication input out text.toUTF8 tag)} | {repr (groupRead input out text.toUTF8 tag)}"
#eval runProbe
