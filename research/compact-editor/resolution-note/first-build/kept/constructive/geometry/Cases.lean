import Geometry
import PackageFirst
import Editor.ResolutionCache
open Editor Header Dynamic ResolutionNote
open private metadata storage from Editor.ResolutionNote

private def check (file edited : String) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let actual ← IO.FS.readBinFile edited
  let f := format src
  let ((pt,ps),(st,ss)) ← IO.ofExcept (readDirectory src)
  let some ns ← IO.ofExcept (namedNames? src) | throw (IO.userError "no dynamic readers")
  let desc ← IO.ofExcept (← ResolutionSearch.descriptor ns)
  let names ← IO.ofExcept (Section.stringTable src ss)
  let (mem,_) ← IO.ofExcept (storage src ps ss)
  let spans := Joint.inputsSpans ps ss mem
  let record := encode f desc
  let room := [⟨0,f.headerSize⟩,pt,st]
  let (off,va,writes) ← IO.ofExcept (freshPlace src record ps ss room mem spans 4 none (some 4))
  let mid := emit src writes
  let (_,pre) ← IO.ofExcept (Section.rows mid true)
  let some ph := pre.find? (·.kind == 4) | throw (IO.userError "missing PT_NOTE")
  let (limit,ws) := metadata f src st ss names ph mid.size off va 0 record.size record.size
  let out := emit mid ws
  let (_,final) ← IO.ofExcept (Section.rows out true)
  let some elected := final.find? (·.base == ph.base) | throw (IO.userError "changed PT_NOTE owner")
  let worlds := pageSizes.filter (compatible final)
  let mapped ← IO.ofExcept (mappedNotes out final elected)
  let spec := Joint.sourcePlace true src record ps ss room mem spans
  let ticket := Joint.firstBuild src desc
  let flags ← IO.ofExcept (f.read src (names.base+8) f.width)
  unless (← IO.ofExcept (inspect src)) == ⟨none,[]⟩ && validDescriptor desc &&
      !(ps.any (·.kind == 4)) && flags &&& 2 == 0 && ss.size+1 < 0xff00 && names.va == 0 &&
      desc.size < 2^32 && preserves src spans writes && limit < f.limit &&
      preserves mid (fileReaders pre mem.ranges ++ spans) ws && !worlds.isEmpty &&
      mapped == List.replicate worlds.length record && out == actual &&
      (← IO.ofExcept (inspect actual)) == ⟨some (some desc),[desc]⟩ do throw (IO.userError "unmet proviso")
  IO.println s!"{ps.size} original program rows, {worlds} compatible output pages, {off}/{va} file/VA, literal placement {spec.isSome}, full original qualifier {ticket.isSome}"
#eval show IO Unit from do
  check (← IO.getEnv "SRC").get! (← IO.getEnv "OUT").get!
