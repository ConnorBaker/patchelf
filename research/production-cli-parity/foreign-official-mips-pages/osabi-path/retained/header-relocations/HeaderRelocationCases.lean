import HeaderRelocs
import PureMode
open Patchelf Elf ClassView StoredNeeded OsAbiCheck
namespace HeaderRelocationCases

def original (src : ByteArray) (code : UInt8) : Except String (HeaderRelocations src (src.set! 7 code)) := do
  let r ← ModeVirtual.header src []
  let ⟨fit⟩ ← ModeVersions.needProof (7<src.size) "missing OS ABI"
  let ⟨id⟩ ← ModeVersions.needProof (Licensed src (words code) [⟨0,7⟩]) "identity"
  let ⟨ph⟩ ← ModeVersions.needProof (Licensed src (words code) [⟨r.h .phoff,r.h .phnum*r.h .phentsize⟩]) "ph"
  let ⟨sh⟩ ← ModeVersions.needProof (Licensed src (words code) [⟨r.h .shoff,r.h .shnum*r.h .shentsize⟩]) "sh"
  headerRelocations src code r.model fit r.source (header_view r code fit id ph sh)

def proven (src : ByteArray) (code : UInt8) (force : Bool) :
    Except String {out // retainRuntimeRelocations src out=.ok ()} := do
  let h ← original src code
  let q ← ModeCommand.pureSource (src.set! 7 code) "/nonexistent".toUTF8 force
  return ⟨_,h.finish _ q.retained.2.2⟩

end HeaderRelocationCases

def relocationCases (args : List String) : IO Unit := do
  for file in args do
    let base ← IO.FS.readBinFile file
    let src := base.set! 7 9
    for code in ([3,9] : List UInt8) do
      let stage := src.set! 7 code
      let got := HeaderRelocationCases.original src code
      let lower := got.map fun h => h.tables.toList.map (fun t => (t.1.role,t.1.records.size))
      let actual := retainRuntimeRelocations src stage
      let joins := [false,true].map fun force => (HeaderRelocationCases.proven src code force).map (fun o => o.val.size)
      IO.println s!"{System.FilePath.fileName file} {code} original={repr lower} actualHeader={repr actual} joins={repr joins}"
#eval show IO Unit from do
  let some inputs ← IO.getEnv "RELOCATION_CASES" | throw (IO.userError "missing fixtures")
  relocationCases (inputs.splitOn ":")
