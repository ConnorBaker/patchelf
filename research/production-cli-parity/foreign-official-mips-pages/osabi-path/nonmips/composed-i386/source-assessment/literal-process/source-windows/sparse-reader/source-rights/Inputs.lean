import SourceRights
import PublicationResources
open Patchelf Elf ClassView StoredNeeded I386Image PoolAppend
private def extract (r : Except String α) := match r with | .ok _ => "ok" | .error e => e
def caseInput (input staged : ByteArray) (tag : Nat) : Except String (String × String × Array (Nat×Nat×Nat×Bool)) := do
  let o ← original staged "$ORIGIN/libs".toUTF8
  let q ← o.prepare tag 4096
  let p := q.stage.model o
  let ⟨g⟩ ← p.enroll
  let ((d,ph,_),_) ← (tables input.size).run input
  let old ← runtimeNoteAreas d input.size ph
  let ((v,prog,_),_) ← (tables p.size).readWith p.window
  let areas ← runtimeNoteAreas v p.size prog
  let pairs := (old.zip areas).toArray.map fun (a,b) => (a.segment,a.area.pos,b.area.pos,a.area.bytes input==p.window b.area)
  return (extract (CacheRights.admit input p g),extract (p.cacheReads input g),pairs)
#eval (do
 let dir ← IO.getEnv "I386_DIR" <&> (·.get!)
 for file in ["upstream","split","direct","abi-active-7","abi-active-8","split-PHT","double","cache"] do
  let b ← IO.FS.readBinFile (dir++"/"++file)
  for code in [0,3] do
   for tag in [15,29] do
    let s := b.set! 7 code
    IO.println (file,code,tag,repr (caseInput b s tag))
 : IO Unit)
