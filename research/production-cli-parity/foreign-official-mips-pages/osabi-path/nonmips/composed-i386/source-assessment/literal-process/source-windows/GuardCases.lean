import PublicationResources
import I386Process
open Patchelf Elf ClassView StoredNeeded I386Image PoolAppend CLI GroupDispatch ClassLiteral
private def prepared (input : ByteArray) (code : UInt8) (tag : Nat) : Except String Model := do
  let v ← view input
  let staged ← setClassOsAbi v input code
  let o ← original staged "$ORIGIN/libs".toUTF8
  let q ← o.prepare tag 4096
  let s ← q.observe o
  let p := q.stage.model o
  let _ ← q.publication input o s code
  return p

private def change (p : Model) (i : Nat) : Model :=
  {p with ws := ((⟨i,1⟩,ByteArray.mk #[p.src[i]!.xor 1])::p.ws)}

private def passed (r : Except String α) : String := match r with
 | .ok _ => "ok"
 | .error e => e

private def run : IO Unit := do
  let some path ← IO.getEnv "I386_INPUT" | throw (IO.userError "I386_INPUT required")
  let some dest ← IO.getEnv "I386_DEST" | throw (IO.userError "I386_DEST required")
  let src ← IO.FS.readBinFile path
  let x := (ByteArray.mk #[4,7,8]).toByteSlice 1 3
  let y := (ByteArray.mk #[7,8,9,0]).toByteSlice 0 2
  unless x==y && x.start != y.start && x.byteArray.size != y.byteArray.size do throw (IO.userError "slice comparator")
  IO.println (x.start,y.start,x.byteArray.size,y.byteArray.size,x==y)
  for code in [0,3] do
    for tag in [15,29] do
      let p ← IO.ofExcept (prepared src code tag)
      let os ← IO.ofExcept (osPathPayloads src)
      let new ← IO.ofExcept (osPathPayloads p.out)
      let some (kind,a) := os[0]? | throw (IO.userError "no original OS payload")
      let some (_,b) := new[0]? | throw (IO.userError "no new OS payload")
      unless src != p.out && os==new && os.size==1 && a.size==28 && a.byteArray.size != b.byteArray.size do
        throw (IO.userError "positive OS data mismatch")
      let requested := "$ORIGIN/libs".toUTF8
      let publish (bytes : ByteArray) := publishFlagFile (pathArgs requested dest (tag==15) #[path])
        (opts dest (tag==15) false) ⟨path⟩ src bytes
      IO.FS.writeBinFile dest "sentinel".toUTF8
      publish p.out
      unless (← IO.FS.readBinFile dest)==p.out do throw (IO.userError "publisher bytes")
      IO.println (code,tag,kind,a.start,b.start,a.size,a.byteArray.size,b.byteArray.size,"published")
      if code==0 && tag==29 then
        let v ← IO.ofExcept (view src)
        let some note := v.segments.find? (·.kind==4) | throw (IO.userError "no NOTE")
        for (label,i) in [("EH-inside",a.start),("EH-after",a.start+a.size),("NOTE-descriptor",note.file.pos+20)] do
          let mutant := change p i
          let ⟨frame⟩ ← IO.ofExcept mutant.enroll
          let osResult := passed (mutant.osReads src frame)
          let cacheResult := passed (mutant.cacheReads src frame)
          let actualCache := passed ((noRuntimeCache mutant.out.size).run mutant.out)
          let visible := os==(←IO.ofExcept (osPathPayloads mutant.out))
          IO.FS.writeBinFile dest "sentinel".toUTF8
          let accepted ← try publish mutant.out; pure true catch _ => pure false
          unless accepted == visible do throw (IO.userError "unexpected publish")
          unless (←IO.FS.readBinFile dest)==(if accepted then mutant.out else "sentinel".toUTF8) do
            throw (IO.userError "destination bytes")
          IO.println (label,i,osResult,cacheResult,actualCache,visible,accepted)
#eval run
