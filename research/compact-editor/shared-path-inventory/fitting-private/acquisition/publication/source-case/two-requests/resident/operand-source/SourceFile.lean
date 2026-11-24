import Projected
import Original
import Map
import MappedOperands
import Local
import File
open Editor Editor.Dynamic
open private Image Image.ps Image.ss Image.dynamic Image.objectValues Image.operands Image.pool Image.strtab Image.references Image.dynamicObjects Image.editReads
  Reference Reference.toOperand Reference.name Operand Operand.role Operand.index Operand.width
  image readings observedAt hasProgram pathRetirement from Editor.Dynamic
namespace Resident
deriving instance DecidableEq for Header.Area, Header.Entry, Operand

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
def Result (src : ByteArray) (old new : String) : Prop :=
  ∃ ws, prediction src (replaceNeeded [(old.toUTF8,new.toUTF8)]) = .ok ws ∧ ws.length = 2 ∧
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

private def test (p : Prop) [Decidable p] := if h : p then some (PLift.up h) else none

def sourceFile (src : ByteArray) (old new : String) : Option (PLift (Result src old new)) := do
  let req := replaceNeeded [(old.toUTF8,new.toUTF8)]
  let e ← NeededGeometry.original src new.toUTF8
  let view := fun k => Fit.Local.inFile (NeededGeometry.shape e.tables e.f e.dyn e.str e.load e.p e.l (e.q.active k)) src
  let v := view e.q.old
  let fresh := view e.n
  have ⟨originImage,geom⟩ := NeededGeometry.images e.condition
  have hv : image src = .ok v := originImage
  let ⟨single⟩ ← test (∀ r ∈ e.q.before ++ e.q.after, r.1 ≠ 1)
  let ⟨rs,hr⟩ ← (witness (Image.references v src)).toOption
  let ⟨support,hs⟩ ← (witness (Image.editReads v src rs req)).toOption
  let pick := winner (Image.pool v) req
  let ws := rs.foldl (writes (Header.format src) req pick) []
  let out := Header.emit src ws
  let ⟨program⟩ ← test (hasProgram (Image.ps v) = true)
  let ⟨noPath⟩ ← test ((pathRetirement v src support.2 rs req false).toOption = some [])
  let ⟨roles⟩ ← test (∀ r ∈ rs, (req (Operand.role (Reference.toOperand r),Reference.name r)).1 = Operand.role (Reference.toOperand r))
  let ⟨changed⟩ ← test (∀ r ∈ rs, let n := (req (Operand.role (Reference.toOperand r),Reference.name r)).2
      n ≠ Reference.name r → 0 ∉ n.data ∧ firstStored (Image.pool v) (Operand.index (Reference.toOperand r)) n = some (pick r) ∧
        pick r < 256^(Operand.width (Reference.toOperand r)))
  let path ← ((readings rs).find? (fun n => n.1 == .dynamic 29)).map Prod.snd
  let ⟨originalNames⟩ ← test (tracked (readings rs) = [(.dynamic 1,old.toUTF8),(.dynamic 29,path),(.versionFile,old.toUTF8)])
  let idx := assignResident pick false (fun _ _ _ => Or.inl rfl) roles changed
  let ⟨resource⟩ ← test (cacheMarker src = false ∧ Header.preserves src support.2 ws = true ∧ ws.length = 2)
  let ⟨head⟩ ← test ((Header.check src).toOption = some ())
  let ⟨put⟩ ← test (ws = NeededGeometry.assignment e.q e.pos e.v e.n)
  have hf : image out = .ok fresh := by
    change image (Header.emit src ws) = _
    rw [put]; exact geom
  let ⟨changedNames⟩ ← test ((readings rs).map req ≠ readings rs)
  let ⟨obj,ho⟩ ← (witness (Image.dynamicObjects v src)).toOption
  let ⟨agree⟩ ← test (Fit.Local.permits (Image.objectValues v).run src ws = true)
  let objs := objectsAfter (v := v) (fresh := fresh) rfl rfl agree ho
  let ⟨prior⟩ ← test (∀ r ∈ rs, (StringPool.lookup (Image.pool v) (Operand.index (Reference.toOperand r))).toOption = some (Reference.name r))
  let ⟨numbers⟩ ← PackageOperands.mapped src ws v fresh e.n rs req (e.q.mapNeeded e.n single) rfl rfl
  have ok {α : Type} {x : Except String α} {a : α} (one : x.toOption = some a) : x = .ok a := by cases x <;> simp_all [Except.toOption]
  let ⟨ha,names⟩ := projected (v := fresh) (p := Image.pool v) rfl numbers (fun r hr => ok (prior r hr)) roles (fun r hr diff => (changed r hr diff).2.1)
  have exactEdit := finish hv program hr hs (by cases eq : pathRetirement v src support.2 rs req false <;> simp_all [Except.toOption])
      idx resource.1 resource.2.1 hf ⟨obj,ho,objs⟩ ha names
  have different : out ≠ src := by
    intro same
    have newObs := (observedAt hf ha).trans (congrArg Except.ok names)
    rw [same,observedAt hv hr] at newObs
    exact changedNames (Except.ok.inj newObs).symm
  have actual : prediction src req = .ok ws := by simp only [prediction,hv,hr,bind,Except.bind]; rfl
  return ⟨ws,actual,resource.2.2,exactEdit,⟨_,path,observedAt hv hr,originalNames,(observedAt hf ha).trans (congrArg Except.ok names)⟩,
    ⟨obj,by rw [hv]; exact ho,by change (image out >>= _) = _; rw [hf]; exact objs⟩,fun name w env wr plain quiet read =>
    file name old new plain (by cases eq : Header.check src <;> simp_all [Except.toOption]) resource.1 different (exactEdit none) quiet read⟩
end Resident
