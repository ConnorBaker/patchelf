import NeededGeometry
import NeededOperands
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

private theorem objectsAfter {v fresh : Image} {src ws os}
    (sections : Image.ss fresh = Image.ss v) (owner : Image.dynamic fresh = Image.dynamic v)
    (safe : Fit.Local.permits (Image.objectValues v).run src ws = true)
    (prior : Image.dynamicObjects v src = .ok os) :
    Image.dynamicObjects fresh (Header.emit src ws) = .ok os := by
  have same : Image.objectValues fresh = Image.objectValues v := by simp only [Image.objectValues,sections,owner]
  rw [Image.dynamicObjects,same,Fit.Local.same _ _ _ safe]
  exact prior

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
  let e ← NeededGeometry.original src new.toUTF8
  let view := fun k => Fit.Local.inFile (NeededGeometry.shape e.tables e.f e.dyn e.str e.load e.p e.l (e.q.active k)) src
  let v := view e.q.old
  let fresh := view e.n
  have hv : image src = .ok v := e.input
  let rs := e.refs
  have hr : Image.references v src = .ok rs := e.readRefs
  let ⟨support,hs⟩ ← (witness (Image.editReads v src rs req)).toOption
  let pick := winner (Image.pool v) req
  let ws := rs.foldl (writes (Header.format src) req pick) []
  let out := Header.emit src ws
  let ⟨program⟩ ← verified (hasProgram (Image.ps v) = true)
  let ⟨noPath⟩ ← verified ((pathRetirement v src support.2 rs req false).toOption = some [])
  have roles (r : Reference) (_ : r ∈ rs) : (req (Operand.role (Reference.toOperand r),Reference.name r)).1 = Operand.role (Reference.toOperand r) := by
    dsimp only [req,replaceNeeded]; split <;> rfl
  let ⟨changed⟩ ← verified (∀ r ∈ rs, let n := (req (Operand.role (Reference.toOperand r),Reference.name r)).2
      n ≠ Reference.name r → 0 ∉ n.data ∧ firstStored (Image.pool v) (Operand.index (Reference.toOperand r)) n = some (pick r) ∧
        pick r < 256^(Operand.width (Reference.toOperand r)))
  let path ← ((readings rs).find? (fun n => n.1 == .dynamic 29)).map Prod.snd
  let ⟨originalNames⟩ ← verified (tracked (readings rs) = [(.dynamic 1,old.toUTF8),(.dynamic 29,path),(.versionFile,old.toUTF8)])
  let idx := assignResident pick false (fun _ _ _ => Or.inl rfl) roles changed
  let ⟨resource⟩ ← verified (cacheMarker src = false ∧ Header.preserves src support.2 ws = true)
  let ⟨head⟩ ← verified ((Header.check src).toOption = some ())
  let ⟨put⟩ ← verified (ws = NeededGeometry.assignment e.q e.pos e.v e.n)
  have hf : image out = .ok fresh := by
    change image (Header.emit src ws) = _
    rw [put]; exact e.output
  let ⟨changedNames⟩ ← verified ((readings rs).map req ≠ readings rs)
  let ⟨obj,ho⟩ ← (witness (Image.dynamicObjects v src)).toOption
  let ⟨agree⟩ ← verified (Fit.Local.permits (Image.objectValues v).run src ws = true)
  let objs := objectsAfter (v := v) (fresh := fresh) rfl rfl agree ho
  let ⟨numbers⟩ ← PackageOperands.mapped src ws v fresh e.n rs req (e.q.mapNeeded e.n e.only) rfl rfl
  let ⟨ha,names⟩ := projected (v := fresh) (p := Image.pool v) rfl numbers (originalSpellings v src hr) roles (fun r hr diff => (changed r hr diff).2.1)
  have exactEdit := finish hv program hr hs (okOfSome noPath)
      idx resource.1 resource.2 hf ⟨obj,ho,objs⟩ ha names
  have different : out ≠ src := by
    intro same
    have newObs := (observedAt hf ha).trans (congrArg Except.ok names)
    rw [same,observedAt hv hr] at newObs
    exact changedNames (Except.ok.inj newObs).symm
  have actual : prediction src req = .ok ws := by simp only [prediction,hv,hr,bind,Except.bind]; rfl
  return ⟨ws,actual,(by rw [put]; rfl),exactEdit,⟨_,path,observedAt hv hr,originalNames,(observedAt hf ha).trans (congrArg Except.ok names)⟩,
    ⟨obj,by rw [hv]; exact ho,by change (image out >>= _) = _; rw [hf]; exact objs⟩,fun name w env wr plain quiet read =>
    file name old new plain (okOfSome head) resource.1 different (exactEdit none) quiet read⟩

def sourceFile (src : ByteArray) (old new : String) : Option (PLift (Result src old new)) :=
  (certifiedWrites src old new).map fun w => ⟨w.val,w.property⟩

end Resident
