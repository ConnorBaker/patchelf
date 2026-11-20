import FileRoute
import StaticPublish
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.CLI Patchelf.Research.GeneralRemoval
namespace FirstStage

def FileClaim (m : Bool) (dest : String) (src path : ByteArray) : Prop :=
  ∃ out, firstPathMeaning out (some (pathCode m,path)) = .ok (false,#[]) ∧
    (do let w ← view out; w.dynamicStrings out) = .ok #[(pathCode m,path)] ∧
    ∀ (file : System.FilePath) (w₀ w₁ : Void IO.RealWorld), IO.FS.readBinFile file w₀ = .ok src w₁ →
      flagFile (setArgs m path dest) (setOpts m dest) file w₀ = output dest out w₁

def command (m : Bool) (dest : String) (src path : ByteArray) : Except String (PLift (FileClaim m dest src path)) := do
  let q ← prepareCertificate (setOpts m dest) src path
  let pe := q.parsed
  let e := pe.elf
  let out := encodeEditWith none e q.edit (some src)
  let ⟨next,advanced⟩ ← nativeStep none src pe q.original q.edit q.ready
  let ⟨valid,step⟩ := advanced.down.2
  let ⟨action,meaning,text⟩ := q.result
  let ⟨singleton⟩ ← requireFact "multiple paths" (¬((e.dynamic.getD #[]).countP DynEntry.isRpathish > 1))
  let ⟨nobits⟩ ← requireFact "unbacked DYNAMIC" (((e.findIdxByName ".dynamic".toUTF8).bind (e.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS) = false)
  let ⟨empty⟩ ← requireFact "old path spelling" (Run.dynStrings e .runpath = .ok [] ∧ Run.dynStrings e .rpath = .ok [])
  let ⟨nonempty⟩ ← requireFact "empty" (path.isEmpty = false)
  let ⟨classBytes⟩ ← requireFact "native class" (src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183)
  let ⟨pathless⟩ ← requireFact "linked path" ((do let v ← view src; v.dynamicStrings src) = Except.ok (#[] : Array (Nat × ByteArray)))
  let ⟨names⟩ ← requireFact "section names" (commandSectionNames e = Except.ok ())
  let ⟨kind⟩ ← requireFact "object type" (e.header.objType = 3)
  let part := FileTrailer.split src e
  let ⟨trailer⟩ ← requireFact "opaque original payload" (part.body = src ∧ (part.holes.filter (FileTrailer.hasData src)).isEmpty = true)
  let ⟨os⟩ ← requireFact "original OS payload" ((osPathPayloads src).toOption.map Array.size = some 0)
  let t := syncDtStrszInFile (placed src e q.edit)
  let ⟨std⟩ ← requireFact "placed OS payload" (∀ s ∈ (electedView t).segments.toList, opaqueProgram s = false)
  match note : ResolutionCache.prepareEdit src e with
  | .error why => throw why
  | .ok (base,idx,frame) =>
    let ⟨unchanged⟩ ← requireFact "cache edit" (base = src ∧ frame.isNone = true)
    have cache : ResolutionCache.prepareEdit src e = .ok (src,idx,none) := by rw [note,unchanged.1,Option.isNone_iff_eq_none.mp unchanged.2]
    let different := newBytes src out path m pathless text
    let taken := takePath (setOpts m dest) path src out pe (eq_false singleton) action different step
    let actions := performed m dest path src pe _ nobits empty.1 empty.2 nonempty cache taken
    match sourceView : view src with
    | .error why => throw why
    | .ok sv =>
      let some symNames := sv.sections[sv.names]? | throw "names"
      let ⟨used⟩ ← requireFact "linked names" (sv.sections[sv.names]? = some symNames)
      let ⟨visible⟩ ← requireFact "unnamed section" (((sv.sections.toList.drop 1).any fun s => s.name == 0 ||
        (s.name < symNames.file.len && src[symNames.file.pos+s.name]? == some 0)) = false)
      let ⟨missingCache⟩ ← requireFact "named cache" ((sv.section src ".note.nixos.ldcache").isOk = false)
      let some dyn := (sv.section src ".dynamic").toOption | throw "linked DYNAMIC"
      let some pool := (sv.section src ".dynstr").toOption | throw "linked pool"
      let some j := (uniqueIndex sv.sections (· == pool) "dynamic string pool").toOption | throw "pool owner"
      let ⟨bound⟩ ← requireFact "linked original roles" (sv.section src ".dynamic" = .ok dyn ∧ sv.section src ".dynstr" = .ok pool ∧ uniqueIndex sv.sections (· == pool) "dynamic string pool" = .ok j)
      match miss : runtimeStrings sv src, read : StoredRunpath.read src, capacity : StoredRunpath.capacityPlan src with
      | .error why, .error old, .error cap =>
        have linked : sv.dynamicStrings src = .ok #[] := by simpa only [sourceView,Bind.bind,Except.bind] using pathless
        let route := alternate src path m sv dyn pool sourceView read capacity linked bound.1 bound.2.1 bound.2.2 missingCache nonempty miss
        have osBefore : osPathPayloads src = .ok #[] := by
          cases h : osPathPayloads src with
          | error => simp [h,Except.toOption] at os
          | ok xs =>
            have size : xs.size = 0 := by simpa [h,Except.toOption] using os
            rw [Array.eq_empty_of_size_eq_zero size]
        let fresh := elected none src e q.edit q.ready.mask q.ready.fits q.ready.width q.ready.separate q.ready.geometry
        let osAfter := emptyPayload out (electedView t) fresh std
        return ⟨by
          refine ⟨out,meaning,text,fun file w₀ w₁ opened => ?_⟩
          rw [fileRoute m dest path src out file pe next w₀ w₁ opened (by simp [classBytes.1,classBytes.2.1])
            route q.original names kind trailer.1 trailer.2 actions valid]
          exact congrFun (publish m dest path src out file classBytes.1 classBytes.2.2 osBefore osAfter
            (noWarning src out sv symNames sourceView used visible)) w₁⟩
      | _, _, _ => throw "additional original runtime/storage role"

end FirstStage
#print axioms FirstStage.command
