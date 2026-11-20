import AdaptivePackagingRunpath
import PackagingAppendUseful
open ElfDenotation Growth LocalRoles RoleCore AdaptivePackagingRunpath

@[noinline] def invoke (kind : Nat) (src : Buffer) (text : Text) : Except String (String × Buffer × Buffer) :=
  if kind == 0 then (run src text).map fun r => (r.policy,r.middle,r.output)
  else (PackagingAppend.run src text).map fun r => (r.policy,r.middle,r.output)

def cpuTicks : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/stat"
  let fields := ((s.splitOn ") ").getLast!).splitOn " "
  return fields[11]!.toNat! + fields[12]!.toNat!

def main (args : List String) : IO Unit := do
  let [file,text] := args | throw (IO.userError "INPUT TEXT")
  let bytes := text.toUTF8.data.toList
  if ok : ∀ b∈bytes,b≠0 then
    for kind in [0,1,1,0,0,1,1,0] do
      let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
      let ticks ← cpuTicks
      let start ← IO.monoNanosNow
      let value := invoke kind src ⟨bytes,ok⟩
      let stop ← IO.monoNanosNow
      let used := (← cpuTicks)-ticks
      match value with
      | .ok (policy,middle,output) =>
        let mid := middle.toByteArray
        let dst := output.toByteArray
        IO.println s!"{kind}\t{stop-start}\t{used}\t{policy}\t{hash mid}\t{hash dst}"
      | .error e => IO.println s!"{kind}\t{stop-start}\t{used}\t{e}"
  else throw (IO.userError "embedded NUL")
