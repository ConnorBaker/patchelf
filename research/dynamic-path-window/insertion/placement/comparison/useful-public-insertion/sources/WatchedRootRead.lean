import MappedScheduleRead
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SectionVersions SharedDocument NamedSectionTable

/-- A source-elected watch retains its originally elected section bytes under both actual origins. -/
theorem readWatch (src : Buffer) (w : ProgramSchedule src.size) (ps : List Program)
    (watch : InsertionContext.Watch) (off : Nat)
    (admit : window? src w ps watch.address watch.size off (fun i => src.byte (off+i.val)) = true) :
    ∃ extent, mapExtent (w.emit src) ps watch.address watch.size = .ok extent ∧
      extentBytes extent = toByteArray (fun i : Fin watch.size => src.byte (off+i.val)) ∧
      off+watch.size ≤ (w.emit src).size ∧ extentBytes extent =
        ByteArray.mk (Array.ofFn fun i : Fin watch.size => (w.emit src).byte (off+i.val)) := by
  obtain ⟨e,reads,kept,bound,wire⟩ := readWindow src w ps _ _ _ _ admit
  exact ⟨e,reads,kept,bound,kept.trans wire.symm⟩

/-- The relocated GOT root has the same word at the actual mapped and section origins.
The old numeric root need not survive. The actual qualifiedSites sub-read decodes it. -/
theorem readGot (src : Buffer) (w : ProgramSchedule src.size) (ps : List Program)
    (word : Bytes 8 ≃ UInt64) (address off : Nat) (root : UInt64)
    (admit : window? src w ps address 8 off (word.symm root) = true) :
    ∃ e raw, mapExtent (w.emit src) ps address 8 = .ok e ∧
      ((GrowRead.readSpan (⟨off⟩ : Span 8)).run (w.emit src)).value = .ok raw ∧
      word raw = root ∧ extentBytes e =
        ByteArray.mk (Array.ofFn fun i : Fin 8 => (w.emit src).byte (off+i.val)) := by
  let wanted := word.symm root
  obtain ⟨e,reads,kept,bound,wire⟩ := readWindow src w ps address 8 off wanted admit
  have decode : word wanted = root := word.apply_symm_apply root
  refine ⟨e,wanted,reads,?_,decode,kept.trans wire.symm⟩
  rw [GrowRead.readSpan_field _ _ bound]
  apply congrArg Except.ok
  funext i
  have atI := congrArg (fun (a : ByteArray) => a.data[i.val]?) wire
  have fits : off+i.val < (w.emit src).size := by have := i.isLt; omega
  simpa [wanted,toByteArray,Buffer.byte,fits,Span.field,Field.getBytes,Field.index,i.isLt] using atI

end ElfDenotation.TypedGapInsertion.ContextReads
