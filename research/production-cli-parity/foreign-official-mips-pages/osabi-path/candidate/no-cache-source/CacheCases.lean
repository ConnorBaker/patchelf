import GroupCache
import TableMode
open Patchelf Elf ClassView StoredNeeded CLI
def cacheCase (source text : ByteArray) (force : Bool) :
    Except String (Nat × Bool) := do
  let src := source.set! 7 9
  let stage := src.set! 7 0
  let ⟨bound⟩ ← ModeVersions.needProof (7<src.size) "short source"
  let mode ← ModeWitness.acquire stage text (if force then 15 else 29)
  let _ ← OsAbiCheck.cacheSource src 0 bound mode.ws
  let tagResult := emit stage mode.ws
  return (mode.ws.length,(cachePublication src tagResult (fun _=>.error "")).isOk)
def runSourceCache : IO Unit := do
  let some inputs ← IO.getEnv "ELF_CASES" | throw (IO.userError "ELF_CASES missing")
  for path in inputs.splitOn ":" do
    let source ← IO.FS.readBinFile path
    let src := source.set! 7 9
    let text := (if (System.FilePath.fileName path)==some "named-cache" then "$ORIGIN/libs" else "/nonexistent").toUTF8
    IO.println (System.FilePath.fileName path,repr (cacheCase source text true),repr (cacheCase source text false),
      repr ((noRuntimeCache src.size).run src).toOption.isSome,
      repr ((cachePublication src (src.set! 7 0) (fun _=>.error "")).map (fun _=>())),
      repr ((cachePublication src src (fun _=>.error "")).map (fun _=>())))
#eval runSourceCache
