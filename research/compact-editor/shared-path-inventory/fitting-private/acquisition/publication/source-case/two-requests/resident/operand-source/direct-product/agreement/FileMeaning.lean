import Matched
import SourceFile
open Editor Header Dynamic Acquisition VersionOptic
open private Image Image.mk Image.ss Image.ps Image.metadata Image.load Image.dynamic Image.pointer Image.length Image.active Image.strtab Image.pool
  Image.operandQuery Image.operands Image.references Reference Reference.mk Operand Operand.index image geometryQuery readings from Editor.Dynamic
open private whole from Matched
namespace FileMeaning

private def withImage (g : Section.Table × Section.Table → Reading Image) (b : ByteArray) := do
  let tables ← readDirectory b
  let v ← (g tables).run.run b
  return Image.mk (Image.ss v) (Image.ps v) (Image.metadata v) (Image.strtab v) (Image.load v) (Image.dynamic v)
    (Image.pointer v) (Image.length v) (Image.active v) ((Image.strtab v).file.bytes b)

private def withRefs (query : Image → Nat → Reading (List Operand)) (v : Image) (b : ByteArray) :
    Except String (List Reference) := do
  (← (query v b.size).run.run b).mapM fun op => return Reference.mk op (← StringPool.lookup (Image.pool v) (Operand.index op))

private def stagedQuery := whole VersionSurface.wordQuery

private theorem sameImage : image = withImage NeededGeometry.factored := by
  unfold image withImage; simp only [NeededGeometry.sameQuery]

private theorem sameRefs : Image.references = withRefs stagedQuery := by
  funext v b
  unfold Image.references Image.operands withRefs stagedQuery
  simp only [show (Image.operandQuery v b.size).run.run b =
    ((whole VersionSurface.wordQuery v b.size).run.run b) from VersionPermission.wholeValue b v]

/-- Any downstream computation with these two consumer interfaces has the same
    entire return value. They include exceptions, ordered rosters and file bytes. -/
theorem sameFor (k : (ByteArray → Except String Image) → (Image → ByteArray → Except String (List Reference)) → α) :
    k image Image.references = k (withImage NeededGeometry.factored) (withRefs stagedQuery) := by rw [sameImage,sameRefs]

private def namesWith (get : ByteArray → Except String Image) (refs : Image → ByteArray → Except String (List Reference))
    (b : ByteArray) : Except String Observations := do
  return readings (←refs (←get b) b)

theorem publicNames (b : ByteArray) :
    observe b = namesWith (withImage NeededGeometry.factored) (withRefs stagedQuery) b :=
  sameFor (fun get refs => namesWith get refs b)

private def planWith (get : ByteArray → Except String Image) (refs : Image → ByteArray → Except String (List Reference))
    (src : ByteArray) (request : Request) : Except String Writes := do
  let v ← get src
  return (← refs v src).foldl (Resident.writes (format src) request (Resident.winner (Image.pool v) request)) []

theorem publicPrediction (b : ByteArray) (r : Request) :
    Resident.prediction b r = planWith (withImage NeededGeometry.factored) (withRefs stagedQuery) b r :=
  sameFor (fun get refs => planWith get refs b r)

/-- Two successful certificates with the ordinary elected plans specify the same
    bytes to publish for every source and request. No source-set sampling is used. -/
theorem publication (b : ByteArray) (r : Request) (a z : Writes)
    (old : Resident.prediction b r = .ok a)
    (new : planWith (withImage NeededGeometry.factored) (withRefs stagedQuery) b r = .ok z) :
    a = z ∧ emit b a = emit b z := by
  have eq := Except.ok.inj (old.symm.trans ((publicPrediction b r).trans new))
  exact ⟨eq,congrArg _ eq⟩
end FileMeaning
#print axioms FileMeaning.publication
