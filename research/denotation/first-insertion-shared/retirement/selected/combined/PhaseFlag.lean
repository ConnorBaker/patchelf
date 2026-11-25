import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Dynamic
open private image precedingSpace from Editor.Dynamic

/-- Apply the existing preceding-row assignment to the successful SET file. -/
def oneFlag (staged : ByteArray) : Except String ByteArray := do
  let v ← image staged
  let bytes := prefixBytes (Header.format staged) [(flags1,nodeflib)] .empty
  let space ← precedingSpace v v staged bytes.size
  return Header.emit staged (← space.assignment staged bytes)

#eval show IO Unit from do
  let some source ← IO.getEnv "JOINT_STAGE" | throw (IO.userError "missing SET output")
  let some target ← IO.getEnv "JOINT_PHASE_FLAG" | throw (IO.userError "missing destination")
  IO.FS.writeBinFile target (← IO.ofExcept (oneFlag (← IO.FS.readBinFile source)))
