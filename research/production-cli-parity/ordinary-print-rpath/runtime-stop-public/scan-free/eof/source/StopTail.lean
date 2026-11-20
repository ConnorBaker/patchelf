import StopQualified
import EmitSuffix
namespace Patchelf.Research.StopTail
open Elf CLI ClassView StoredNeeded RuntimePathStop StopQualified

/-- Both parsed buffers come from the original file. The prefix's existing
source certificate pays for its actual removal and the step validator. -/
structure Source (src body : ByteArray) (pe : ParsedElf) (rr rb : Read) : Prop where
  original : parse src = .ok pe
  base : StopQualified.Resources body pe rb
  splitBody : (FileTrailer.split src pe.elf).body = body
  slices : body = src.extract 0 body.size
  fits : body.size ≤ src.size
  prior : (StoredRunpath.read src).isOk = false
  native : (src[4]? == some 1 || src[5]? == some 2) = false
  notX86 : (src[18]? == some 62) = false
  notMips : linuxMips32 src = false
  fullRead : read src = .ok rr
  fullLive : rr.rows.all DynamicRows.retained = false
  words : rr.words src = rb.words body
  fullLicense : Licensed src (rr.words src) (rr.frame src)
  model : (validationModel src rr).isOk = true
  ownership : FileTrailer.ownership body pe.elf = FileTrailer.ownership src pe.elf
  holes : StopTrailer.active src (FileTrailer.split src pe.elf) = StopTrailer.active body (FileTrailer.split body pe.elf)

theorem publish (s : Source src body pe rr rb) (dest : String) (path : System.FilePath)
    (w₀ w₁ : Void IO.RealWorld) (opened : IO.FS.readBinFile path w₀ = .ok src w₁) :
    let out := emit body (rb.words body) ++ src.extract body.size src.size
    flagFile (GeneralRemoval.request dest) (GeneralRemoval.opts dest) path w₀ = GeneralRemoval.output dest out w₁ ∧
      read out = .ok {rr with rows := rr.rows.filter DynamicRows.retained} := by
  have s₀ := s.base
  obtain ⟨remove,_,different⟩ := computed s₀.reading s₀.present s₀.licensed
  obtain ⟨_,fresh,_⟩ := computed s.fullRead s.fullLive s.fullLicense
  obtain ⟨new,newParse,h,p,sh⟩ := parsed_records rb s₀.parsed s₀.records s₀.namedModel
  have owns := (StopTrailer.ownership_of_records h p sh).trans s.ownership
  have step := StopStep.lifted _ _ _ _ s₀.parsed newParse s₀.pathReaders (retains_relocations s₀.reading s₀.relocations)
  have pieces : src = body ++ src.extract body.size src.size := by
    conv => rhs; lhs; rw [s.slices]
    simp [Nat.max_eq_right s.fits]
  have bytes : emit src (rr.words src) = emit body (rb.words body) ++ src.extract body.size src.size := by
    rw [s.words]
    calc emit src (rb.words body) = emit (body ++ src.extract body.size src.size) (rb.words body) :=
          congrArg (emit · (rb.words body)) pieces
      _ = _ := emit_append s₀.licensed _
  have restore := StopTrailer.restore_prefix (ws := rb.words body) (parts := FileTrailer.split src pe.elf)
    (by simpa only [s.splitBody] using s.slices) (by simpa only [s.splitBody] using s.fits)
    (by simpa only [s.splitBody] using different) new (by simpa only [s.splitBody] using newParse)
    (by simpa only [s.splitBody] using owns) (by simpa only [s.splitBody,← s.ownership] using s₀.trailer.endFit)
    (by simpa only [s.splitBody,s.holes] using s₀.trailer.license)
    (by simpa only [s.holes,← s.ownership] using s₀.trailer.holes)
  rw [s.splitBody] at restore
  obtain ⟨a,b,oldOS,newOS,both,_⟩ := payloads_ready s.fullRead s.fullLicense
  obtain ⟨why,first⟩ := old_error s.prior
  obtain ⟨_,run⟩ := exists_ok s₀.runpath
  obtain ⟨_,rp⟩ := exists_ok s₀.rpath
  let edited := emit body (rb.words body)
  let next : ProgramEditSource := ⟨edited,new,#[],none⟩
  let out := edited ++ src.extract body.size src.size
  have noFrames (f : NoteFrame) (h : (none : Option NoteFrame) = some f) : f.check out = .ok () := by cases h
  have valid := emitted_valid rr s.model
  rw [bytes] at valid newOS fresh
  exact ⟨GeneralRemoval.publish dest path src body edited out pe next none w₀ w₁ opened first s.native s.notX86
    s.notMips s.original s₀.names (fun q => q.2 s₀.kind) s.splitBody s₀.named run rp
    (cache_prepared s₀.reading s₀.noOwner s₀.noNotes).2 remove different step restore noFrames valid
    ⟨a,b,oldOS,newOS,both⟩,fresh⟩
end Patchelf.Research.StopTail
#print axioms Patchelf.Research.StopTail.publish
