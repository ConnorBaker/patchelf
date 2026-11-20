import Refusal
import Fallback
import TruePublic
import ClassIdentity
import StoredSemantic
import StoredFrameSource
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.ClassView.MappedPathSet Patchelf.CLI Patchelf.Research
open Patchelf.Research.FreshPath
namespace OriginalComparison.ForceCLI
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option maxRecDepth 4096
attribute [local irreducible] pathNameSource parse flagFile runFlags normalize setMeaning
def FallbackPub (text dest file : String) (src out : ByteArray) : Prop :=
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ debug, flagFile (args text.toUTF8 dest #[file]) (singleOptions dest debug) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
    runFlags ["--force-rpath","--set-rpath",text,"--output",dest,file] true = runOne file (fun dbg bytes =>
      if bytes = src then (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
                              output ⟨dest⟩ out; warning src out) else next dbg bytes)

def mixedCommand (src : ByteArray) (text dest file : String) :
    Except String {out : ByteArray // FallbackPub text dest file src out ∧
        ∃ roles, pathNameSource src = .ok (some roles) ∧
          (Option.map normalize <$> pathNameRoles out) = .ok (some (setMeaning roles.meaning text.toUTF8 true)) ∧
          VersionSupport.VersionReads src out roles} := do
  let n ← nominal src text.toUTF8
  let e := n.pe.elf
  let some st := e.dynstrIdx.bind (e.sections[·]?) | throw "missing original string pool"
  let some ds := e.dynamic | throw "missing original dynamic rows"
  let some row := (finalTagIndex ds .rpath).bind (ds[·]?) | throw "missing source RPATH"
  let enrolled ← MixedStored.enroll src text.toUTF8 true
  let s := enrolled.val.1
  let ws := enrolled.val.2
  have input := enrolled.property.1
  have stored := enrolled.property.2.1
  have license := enrolled.property.2.2.1
  have eq : n.roles = s := Option.some.inj (Except.ok.inj (n.see.symm.trans input))
  let ⟨sem⟩ ← MixedStored.semanticAt src text.toUTF8 true s ws input ⟨st.offset.val,st.encodedSize⟩ row.value.toNat text.toUTF8.size
  let ⟨frame⟩ ← MixedStored.typedFrame src ws license
  have framed := frame.2
  let ⟨(),valid⟩ ← peek "invalid source" (validateBytes src)
  let ⟨classId⟩ ← ForcedClass.certify src text.toUTF8
  let ⟨ready⟩ ← occurrenceReady s text.toUTF8
  let ⟨osProof⟩ ← FittingOS.qualify src ws
  let ⟨resource⟩ ← Soname.demand (src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183 ∧
    ((view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty) = true ∧
    hasRequestRole s text.toUTF8 = true ∧
    (normalize s.meaning == setMeaning s.meaning text.toUTF8 true) = false) "requires cache-free native source with differing registered meaning"
  let _ : Decidable (Literal text dest file) := by unfold Literal; infer_instance
  if lit : Literal text dest file then
    return ⟨emit src ws,by
      obtain ⟨cls,little,machine,cache,has,neq⟩ := resource
      obtain ⟨checked,actual,versions,finished⟩ := sem
      have denied := Mixed.rejectRead src text.toUTF8 s input ready has neq
      have differs : src ≠ emit src ws := by
        intro same
        rw [← same,denied.1] at checked
        contradiction
      obtain ⟨elected,goal,_⟩ := ready.facts input checked
      obtain ⟨t,opened,_,meaning,_,version,rel,objects⟩ := VersionSupport.Fitting.publication_facts input differs checked
      obtain ⟨a,b,osrc,otgt,same,_⟩ := osProof
      have skip : supported s = false ∨ bounded s = false := eq ▸ n.skip
      have clean := Fitting.ordinary_cleanup src src s skip
      have placed := Mixed.realPlace input elected ready.single ready.plain denied.1 clean classId stored finished
      have native : (src[4]? == some 1 || src[5]? == some 2) = false := by rw [cls,little]; rfl
      have parsed : (parse src).isOk = true := by rw [n.parsed]; rfl
      refine ⟨?_,s,input,actual,versions⟩
      obtain ⟨raw,path,name,named,help,short,ver,replace,sw,op⟩ := lit
      apply run_single _ _ _ _ _ _ _ rfl named (ForceArgs.parsed text dest file raw path name help short ver replace sw op)
      intro dbg w w' read
      have gate := registeredFallback text.toUTF8 dest #[file] dbg ⟨file⟩ src (emit src ws) s native input
        (n.ordinary dest #[file] dbg) denied.2 placed parsed (framed.trans valid) cache w w' read
      have pub := publish text.toUTF8 dest #[file] ⟨file⟩ (singleOptions dest dbg) src (emit src ws) s t cls little machine
        differs ready.plain elected has opened (goal.trans (congrArg Except.ok meaning.symm)) version objects
        ⟨a,b,osrc,otgt,same⟩ rel
      rw [pub] at gate
      exact gate⟩
  throw "expected literal paths"
end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.mixedCommand
