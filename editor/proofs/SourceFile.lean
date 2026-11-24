import WheelStage
import OneInput

/-! The original file and request compute the assignments published by the actual quiet, one-file REPLACE-NEEDED command. -/

open Editor Editor.Dynamic CommandLaw FileReading
open private Word Word.text Word.bytes options fileEdit afterInterpreterPrint from Main
open private Image Image.ps Image.ss Image.dynamic Image.objectValues Image.operands Image.pool
  Image.strtab Image.references Image.dynamicObjects Image.editReads Reference Reference.toOperand
  Reference.name Operand Operand.role Operand.index Operand.width image readings observedAt hasProgram
  pathRetirement from Editor.Dynamic

namespace Resident

def args (file old new : String) := ["--replace-needed",old,new,file]
theorem parsed (file old new : String) (plain : file.startsWith "-" = false) :
    textOptions start (args file old new) =
      pure (some (fileCommand (some file) false none false {} false false none none [(old.toByteArray,new.toByteArray)])) := by
  parseFileOptions plain [args]

theorem file {src out : ByteArray} (file old new : String) (plain : file.startsWith "-" = false)
    (header : Header.check src = .ok ()) (cache : Dynamic.cacheMarker src = false) (changed : out ≠ src)
    (edited : Dynamic.edit src (Dynamic.replaceNeeded [(old.toByteArray,new.toByteArray)]) = .ok out)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env) (read : Editor.SearchPath.readFile file env = .ok src wr) :
    mainBytes ((args file old new).map String.toUTF8) w = CommandLaw.writeResult file out wr := by
  have act : fileEdit src (fileCommand (some file) false none false {} false false none none [(old.toByteArray,new.toByteArray)]) = pure (some out) := by
    simp [fileEdit,afterInterpreterPrint,fileCommand,header,cache,edited,changed,bne,ResolutionCache.edit,IO.ofExcept,
      show ByteArray.empty.isEmpty = true from rfl]
  rw [mainBytes_text,singleCommand _ rfl file false false none {} false none none (parsed file old new plain)]
  exact (atRead _ (readFileMode_quiet quiet read)).trans (publishWrite _ (by rw [act]; rfl))

deriving instance DecidableEq for Header.Area, Header.Entry

open private idx role spelling from Resident
def winner (pool : ByteArray) (req : Request) (r : Reference) : Nat :=
  let i := Operand.index (Reference.toOperand r)
  (firstStored pool i (req (Operand.role (Reference.toOperand r),Reference.name r)).2).getD i

def prediction (src : ByteArray) (request : Request) : Except String Header.Writes := do
  let v ← image src
  return (← Image.references v src).foldl (writes (Header.format src) request (winner (Image.pool v) request)) []

def tracked (rs : Observations) := rs.filter fun n => n.1 == .dynamic 1 || n.1 == .dynamic 29 || n.1 == .versionFile
def AtFile (src out : ByteArray) (old new : String) : Prop :=
  ∀ (name : String) w env wr, name.startsWith "-" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → Editor.SearchPath.readFile name env = .ok src wr →
      mainBytes ((args name old new).map String.toUTF8) w = CommandLaw.writeResult name out wr

def ResultAt (src : ByteArray) (old new : String) (ws : Header.Writes) : Prop :=
  prediction src (replaceNeeded [(old.toUTF8,new.toUTF8)]) = .ok ws ∧ ws.length = 2 ∧
    let request := replaceNeeded [(old.toUTF8,new.toUTF8)]
    let out := Header.emit src ws
    (∀ page, edit src request page = .ok out) ∧
    (∃ before path, observe src = .ok before ∧ tracked before = [(.dynamic 1,old.toUTF8),(.dynamic 29,path),(.versionFile,old.toUTF8)] ∧
      observe out = .ok (before.map request)) ∧
    (∃ os, (image src >>= (Image.dynamicObjects · src)) = .ok os ∧ (image out >>= (Image.dynamicObjects · out)) = .ok os) ∧
    AtFile src out old new

def Result (src : ByteArray) (old new : String) : Prop := ∃ ws, ResultAt src old new ws

private def withFile (src : ByteArray) (old new : String)
    (finish : ∀ (resident : Bool) (ws : Header.Writes) (before : Observations), let req := replaceNeeded [(old.toUTF8,new.toUTF8)]
      Wheel.Delivered src (Header.emit src ws) req → (resident = true → ∀ page, edit src req page = .ok (Header.emit src ws)) →
      observe src = .ok before → observe (Header.emit src ws) = .ok (before.map req) → AtFile src (Header.emit src ws) old new → Option α) : Option α := do
  let req := replaceNeeded [(old.toUTF8,new.toUTF8)]
  let ⟨(resident,ws),action⟩ ← Wheel.ticket src old.toUTF8 new.toUTF8
  let ⟨before,recorded⟩ ← Wheel.acquire (observe src)
  let ⟨changed⟩ ← verified (before.map req ≠ before)
  let ⟨head⟩ ← verified ((Header.check src).toOption = some ())
  let ⟨uncached⟩ ← verified (cacheMarker src = false)
  have after : observe (Header.emit src ws) = .ok (before.map req) := by
    obtain ⟨_,h,j⟩ := action.1.2.1
    exact (Except.ok.inj (h.symm.trans recorded)) ▸ j
  have diff : Header.emit src ws ≠ src := by
    intro eq; rw [eq,recorded] at after; exact changed (Except.ok.inj after).symm
  finish resident ws before action.1 action.2 recorded after fun name _ _ _ plain quiet input =>
    file name old new plain (okOfSome head) uncached diff action.1.1 quiet input

/-- An ordered value witness with actual file publication, including write failures. -/
def _root_.OrderedNames.file (src : ByteArray) (old new : String) : Option {ws : Header.Writes //
    Wheel.Delivered src (Header.emit src ws) (replaceNeeded [(old.toUTF8,new.toUTF8)]) ∧
    AtFile src (Header.emit src ws) old new} :=
  withFile src old new fun _ ws _ action _ _ _ run => some ⟨ws,action,run⟩

/-- The earlier resident case additionally fixes the assignment count, roster and every page. -/
def certifiedWrites (src : ByteArray) (old new : String) : Option {ws : Header.Writes // ResultAt src old new ws} :=
  withFile src old new fun resident ws before action pages recorded after run => do
    let ⟨fits⟩ ← verified (resident = true)
    let ⟨original,pr⟩ ← Wheel.acquire (prediction src (replaceNeeded [(old.toUTF8,new.toUTF8)]))
    let ⟨expected,len⟩ ← verified (original = ws ∧ ws.length = 2)
    let path ← (before.find? (fun n => n.1 == .dynamic 29)).map Prod.snd
    let ⟨roster⟩ ← verified (tracked before = [(.dynamic 1,old.toUTF8),(.dynamic 29,path),(.versionFile,old.toUTF8)])
    return ⟨ws,pr.trans (congrArg Except.ok expected),len,pages fits,⟨before,path,recorded,roster,after⟩,action.2.2,run⟩

def sourceFile (src : ByteArray) (old new : String) : Option (PLift (Result src old new)) :=
  (certifiedWrites src old new).map fun w => ⟨w.val,w.property⟩

end Resident
