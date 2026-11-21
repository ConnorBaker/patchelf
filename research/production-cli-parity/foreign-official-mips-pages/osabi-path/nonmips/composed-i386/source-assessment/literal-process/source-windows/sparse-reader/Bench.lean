import PublicationResources
import StageModel
open Patchelf Elf ClassView StoredNeeded I386Image PoolAppend
@[noinline] private def compareRead (_iteration : Nat) (input : ByteArray) (p : Model) (g : p.Frame) : Bool :=
 (p.cacheReads input g).isOk
private def bench : IO Unit := do
 let input ← IO.FS.readBinFile (← IO.getEnv "I386_INPUT" <&> (·.get!))
 let o ← IO.ofExcept (original input "$ORIGIN/libs".toUTF8)
 let q ← IO.ofExcept (o.prepare 29 4096)
 let p := q.stage.model o
 let ⟨g⟩ ← IO.ofExcept p.enroll
 let start ← IO.monoMsNow
 for i in [:5] do
   unless compareRead i input p g do throw (IO.userError "declined")
 IO.println (p.size,(← IO.monoMsNow)-start)
#eval bench
