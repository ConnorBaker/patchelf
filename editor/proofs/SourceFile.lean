import WheelStage
import OneInput

/-! The original file and request compute the assignments published by the actual quiet, one-file REPLACE-NEEDED command. -/

open Editor Editor.Dynamic CommandLaw FileReading
open private Word Word.text Word.bytes options change afterInterpreterPrint from Main
open private Image Image.ps Image.ss Image.dynamic Image.objectValues Image.operands Image.pool
  Image.strtab Image.references Image.dynamicObjects Image.editReads Reference Reference.toOperand
  Reference.name Operand Operand.role Operand.index Operand.width image readings observedAt hasProgram
  pathRetirement from Editor.Dynamic

namespace Resident

def args (file old new : String) := ["--replace-needed",old,new,file]
theorem parsed (file old new : String) (plain : file.startsWith "-" = false) :
    textOptions start (args file old new) =
      pure (some (fileCommand (some file) false none false {} false false none none [(old.toByteArray,new.toByteArray)])) := by
  simp only [args,textOptions,List.map_cons,List.map_nil]
  unfold start fileCommand
  rw [options,options]
  · simp [options,Option.toArray,Word.bytes]
  all_goals intros; cases (by assumption : Word.text file = _); revert plain; decide +kernel

theorem file {src out : ByteArray} (file old new : String) (plain : file.startsWith "-" = false)
    (header : Header.check src = .ok ()) (cache : Dynamic.cacheMarker src = false) (changed : out ≠ src)
    (edited : Dynamic.edit src (Dynamic.replaceNeeded [(old.toByteArray,new.toByteArray)]) = .ok out)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : IO.FS.readBinFile file env = .ok src wr) :
    mainBytes ((args file old new).map String.toUTF8) w = (do
      try writeOutput file out; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr := by
  have act : change src (fileCommand (some file) false none false {} false false none none [(old.toByteArray,new.toByteArray)]) = pure out := by
    simp [change,afterInterpreterPrint,fileCommand,header,cache,edited,ResolutionCache.edit,IO.ofExcept,
      show ByteArray.empty.isEmpty = true from rfl]
  rw [mainBytes_text,singleCommand _ rfl file false false none {} false none none (parsed file old new plain)]
  simp [fileErrors,fileAction,catchIO,bindIO,readFileMode_quiet quiet read,act,pureIO,changed,bne]
  simp only [← bind_pure_comp,bindIO]
  cases writeOutput file out wr <;> fileResult

deriving instance DecidableEq for Header.Area, Header.Entry

open private idx role spelling from Resident
def winner (pool : ByteArray) (req : Request) (r : Reference) : Nat :=
  let i := Operand.index (Reference.toOperand r)
  (firstStored pool i (req (Operand.role (Reference.toOperand r),Reference.name r)).2).getD i

def prediction (src : ByteArray) (request : Request) : Except String Header.Writes := do
  let v ← image src
  return (← Image.references v src).foldl (writes (Header.format src) request (winner (Image.pool v) request)) []

def tracked (rs : Observations) := rs.filter fun n => n.1 == .dynamic 1 || n.1 == .dynamic 29 || n.1 == .versionFile
def ResultAt (src : ByteArray) (old new : String) (ws : Header.Writes) : Prop :=
  prediction src (replaceNeeded [(old.toUTF8,new.toUTF8)]) = .ok ws ∧ ws.length = 2 ∧
    let request := replaceNeeded [(old.toUTF8,new.toUTF8)]
    let out := Header.emit src ws
    (∀ page, edit src request page = .ok out) ∧
    (∃ before path, observe src = .ok before ∧ tracked before = [(.dynamic 1,old.toUTF8),(.dynamic 29,path),(.versionFile,old.toUTF8)] ∧
      observe out = .ok (before.map request)) ∧
    (∃ os, (image src >>= (Image.dynamicObjects · src)) = .ok os ∧ (image out >>= (Image.dynamicObjects · out)) = .ok os) ∧
    (∀ (name : String) w env wr, name.startsWith "-" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → IO.FS.readBinFile name env = .ok src wr →
      mainBytes ((args name old new).map String.toUTF8) w = (do
        try writeOutput name out; return 0
        catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr)

def Result (src : ByteArray) (old new : String) : Prop := ∃ ws, ResultAt src old new ws

/-- Returns the two computed assignments together with their public file and observation laws. -/
def certifiedWrites (src : ByteArray) (old new : String) : Option {ws : Header.Writes // ResultAt src old new ws} := do
  let req := replaceNeeded [(old.toUTF8,new.toUTF8)]
  let ⟨(resident,ws),h⟩ ← Wheel.ticket src old.toUTF8 new.toUTF8
  let ⟨fits⟩ ← verified (resident = true)
  let ⟨original,pr⟩ ← Wheel.acquire (prediction src req)
  let ⟨expected,len⟩ ← verified (original = ws ∧ ws.length = 2)
  let ⟨before,obs⟩ ← Wheel.acquire (observe src)
  let path ← (before.find? (fun n => n.1 == .dynamic 29)).map Prod.snd
  let ⟨roster,diff⟩ ← verified (tracked before = [(.dynamic 1,old.toUTF8),(.dynamic 29,path),(.versionFile,old.toUTF8)] ∧ before.map req ≠ before)
  let ⟨head⟩ ← verified ((Header.check src).toOption = some ())
  let ⟨uncached⟩ ← verified (cacheMarker src = false)
  have changed : Header.emit src ws ≠ src := by
    intro eq
    obtain ⟨o,pre,post⟩ := h.1.2.1
    have ident := Except.ok.inj (pre.symm.trans obs)
    rw [eq,ident,obs] at post
    exact diff (Except.ok.inj post).symm
  return ⟨ws,pr.trans (congrArg Except.ok expected),len,h.2 fits,⟨before,path,obs,roster,by
    obtain ⟨o,pre,post⟩ := h.1.2.1
    exact (Except.ok.inj (pre.symm.trans obs)) ▸ post⟩,
    h.1.2.2,fun fileName w env wr plain quiet read =>
      file fileName old new plain (okOfSome head) uncached changed h.1.1 quiet read⟩

def sourceFile (src : ByteArray) (old new : String) : Option (PLift (Result src old new)) :=
  (certifiedWrites src old new).map fun w => ⟨w.val,w.property⟩

end Resident
