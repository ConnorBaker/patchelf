import Stepped
import SourceDomain
namespace Patchelf.Research.TinyInterpreter
open Elf CLI

/-- Filesystem and debug actions that precede reading the original file. -/
structure ReadWorld (p : Cli.Parsed) (opts : Options) (src : ByteArray)
    (start finish : Void IO.RealWorld) where
  first : Void IO.RealWorld
  second : Void IO.RealWorld
  third : Void IO.RealWorld
  enable : Log.setEnabled opts.debug start = .ok () first
  options : Log.debug s!"opts = {repr opts}" first = .ok () second
  filename : Log.debug s!"reading {fileOf p}" second = .ok () third
  read : IO.FS.readBinFile (fileOf p) third = .ok src finish

def afterRead (opts : Options) (dest : System.FilePath) (src output : ByteArray) : IO UInt32 := do
  Log.debug s!"read {src.size} bytes; parsing"
  Log.debug s!"parsed: phnum={original.header.phnum} shnum={original.header.shnum} dynstr={original.dynstr.map (·.bytes.size) |>.getD 0}B"
  Log.debug s!"result: bytes ({output.size} bytes)"
  writeWithValidation opts dest output

private theorem left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
private theorem stepWorld {α β : Type} {x : α} (action : IO α) (k : α → IO β)
    (w z : Void IO.RealWorld) (h : action w = .ok x z) : (action >>= k) w = k x z := by
  change EST.bind action k w = _
  simp only [EST.bind,h]

private theorem names : commandSectionNames original = .ok () := by with_unfolding_all rfl

set_option maxRecDepth 8192 in
private theorem action (p : Cli.Parsed) (opts : Options) (dest : System.FilePath) (src out : ByteArray) (next : ProgramEditSource)
    (start finish : Void IO.RealWorld) (env : ReadWorld p opts src start finish)
    (options : optionsOf p = .ok opts)
    (toFile : opts.outputPath = some dest)
    (operand : ((p.positionalArg! "path").as! String).toUTF8 = newPath)
    (sourceParse : parse src = .ok parsed)
    (originalBody : (FileTrailer.split src original).body = src)
    (enc : interpreterBytes opts src original newPath = .ok out)
    (kept : (ProgramEditSource.ofInput src parsed).step out (setInterp := some newPath) = .ok next)
    (same : next.bytes = out)
    (restored : FileTrailer.restore src original (FileTrailer.split src original) next.bytes = .ok out) :
    runSetInterpreter p start = afterRead opts dest src out finish := by
  have resulting : runResultToIO opts (fileOf p) src (.bytes out) =
      writeWithValidation opts dest out := by
    simp [runResultToIO,toFile,left]
  have rd : (BaseIO.toEIO (ε := IO.Error) (IO.FS.readBinFile (fileOf p) |>.toBaseIO)) env.third =
      .ok (.ok src) finish := by simp [BaseIO.toEIO,EIO.toBaseIO,env.read]
  rw [same] at restored
  unfold runSetInterpreter runWithBytes
  rw [options]
  change (Log.setEnabled opts.debug >>= _) start = _
  rw [stepWorld _ _ _ _ env.enable]
  change (Log.debug _ >>= _) env.first = _
  rw [stepWorld _ _ _ _ env.options]
  change (Log.debug _ >>= _) env.second = _
  rw [stepWorld _ _ _ _ env.filename]
  change (BaseIO.toEIO (ε := IO.Error) (IO.FS.readBinFile (fileOf p) |>.toBaseIO) >>= _) env.third = _
  rw [stepWorld _ _ _ _ rd]
  simp only [sourceParse,show parsed.elf = original from rfl, names,operand,originalBody,enc,kept,
    restored,resulting,same,↓left,Except.bind,Bind.bind,Except.pure,Pure.pure,afterRead]

theorem command (p : Cli.Parsed) (opts : Options) (dest : System.FilePath) (src : ByteArray)
    (start finish : Void IO.RealWorld) (env : ReadWorld p opts src start finish)
    (options : optionsOf p = .ok opts) (page : opts.pageSize = some 16)
    (toFile : opts.outputPath = some dest)
    (operand : ((p.positionalArg! "path").as! String).toUTF8 = newPath) (h : Domain src) :
    runSetInterpreter p start = afterRead opts dest src output finish ∧ validateBytes output = .ok () := by
  refine ⟨?_,validated⟩
  exact action p opts dest src output (completed src) start finish env options toFile operand h.sourceParse h.body
    (encoded src opts page (force src h)) (stepped src h.owners h.retainedOctet) rfl (trailer src h)

#print axioms command
end Patchelf.Research.TinyInterpreter
