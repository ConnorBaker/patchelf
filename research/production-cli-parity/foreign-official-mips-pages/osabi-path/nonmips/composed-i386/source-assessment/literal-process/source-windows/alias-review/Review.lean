import PublicationResources
import I386Process
open Patchelf Elf ClassView StoredNeeded I386Image PoolAppend CLI GroupDispatch ClassLiteral
def short (m : Except String α) := match m with | .ok _ => "ok" | .error e => e
def probe (src : ByteArray) (code : UInt8) : Except String (String × Bool × Option UInt8 × Nat) := do
  let v ← view src
  let staged ← setClassOsAbi v src code
  let o ← original staged "$ORIGIN/libs".toUTF8
  let q ← o.prepare 29 4096
  let sample ← q.observe o
  let p := q.stage.model o
  let a ← osPathPayloads src
  let b ← osPathPayloads p.out
  return (short (q.publication src o sample code),a==b,p.out[7]?,p.out.size)
def review (args : List String) : IO Unit := do
  let dir := args.head!
  for label in ["original","7","8","1436","1440"] do
    for (code,abi) in [(UInt8.ofNat 0,"SYSV"),(3,"Linux")] do
      let file := dir++"/"++label
      let dest := file++"-"++abi
      let src ← IO.FS.readBinFile file
      let sentinel := "unchanged".toUTF8
      IO.FS.writeBinFile dest sentinel
      let commandResult ← try
        flagFile (ordered false "$ORIGIN/libs".toUTF8 abi dest false #[file]) (opts dest false false) ⟨file⟩
        pure "ok"
      catch e => pure e.toString
      let out ← IO.FS.readBinFile dest
      IO.println (label,code,repr (probe src code),commandResult,out.size,out==sentinel)
#eval (do let dir ← IO.getEnv "REVIEW_DIR"; review [dir.get!] : IO Unit)
