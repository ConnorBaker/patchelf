import DirectBoundary
import SharedLoadGeometry
import WPSuccess
namespace ElfDenotation.UsefulConstruction
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat
open NameOnly.RuntimeCore SharedDocument DirectSpecification UsefulSuccess
open Replacement.HashCapture Std.WP Lean.Order
set_option experimental.vcgen true
variable {source target : Buffer} {image oldImage : Image}

/-- Membership in the SAME computed source spans, for the actual successful SysV leg. -/
theorem hashSpans_sysv (observed : hashSpans source before = .ok hashes)
    (headerRead : SelectedHash.readSysVHeader source before.image = .ok (some (offset,h)))
    (geometryRead : SelectedHash.sysvGeometry before.hash.symbols.length source.size before.image h = .ok geometry) :
    [(offset,8),(geometry.bucketsOffset,h.buckets.toNat*4),(geometry.chainsOffset,h.count.toNat*4)] ⊆ hashes := by
  have spec : Triple (hashSpans source before) True (fun hashes =>
      [(offset,8),(geometry.bucketsOffset,h.buckets.toNat*4),(geometry.chainsOffset,h.count.toNat*4)] ⊆ hashes)
      (fun _ => True) := by
    vcgen [hashSpans]
    all_goals simp_all [List.subset_def]
  exact spec.post_of_ok trivial observed

/-- The actual GNU leg contributes its complete header, bloom, bucket and chain spans. -/
theorem hashSpans_gnu (observed : hashSpans source before = .ok hashes)
    (headerRead : SelectedHash.readGNUHeader source before.image = .ok (some (offset,h)))
    (geometryRead : SelectedHash.gnuGeometry before.hash.symbols.length source.size before.image h = .ok geometry) :
    [(offset,16),(geometry.bloomOffset,h.bloomCount.toNat*8),
      (geometry.bucketsOffset,h.buckets.toNat*4),(geometry.chainsOffset,geometry.chainCount*4)] ⊆ hashes := by
  have spec : Triple (hashSpans source before) True (fun hashes =>
      [(offset,16),(geometry.bloomOffset,h.bloomCount.toNat*8),
        (geometry.bucketsOffset,h.buckets.toNat*4),(geometry.chainsOffset,geometry.chainCount*4)] ⊆ hashes)
      (fun _ => True) := by
    vcgen [hashSpans]
    all_goals simp_all [List.subset_def]
  exact spec.post_of_ok trivial observed


/-- Scalar decoding uses the SAME successful raw span. -/
theorem hash_words32_replay
    (rawReplay : ∀ raw, ((GrowRead.readSpan (⟨offset⟩ : Span (count*4))).run source).value = .ok raw →
      ((GrowRead.readSpan (⟨offset⟩ : Span (count*4))).run target).value = .ok raw)
    (observed : readWords32Order order source offset count = .ok values) :
    readWords32Order order target offset count = .ok values := by
  unfold readWords32Order at observed ⊢
  cases rawRead : ((GrowRead.readSpan (⟨offset⟩ : Span (count*4))).run source).value with
  | error message => simp [rawRead,Bind.bind,Except.bind] at observed
  | ok raw =>
    rw [rawReplay raw rawRead]
    simpa only [rawRead] using observed

theorem hash_words64_replay
    (rawReplay : ∀ raw, ((GrowRead.readSpan (⟨offset⟩ : Span (count*8))).run source).value = .ok raw →
      ((GrowRead.readSpan (⟨offset⟩ : Span (count*8))).run target).value = .ok raw)
    (observed : readWords64Order order source offset count = .ok values) :
    readWords64Order order target offset count = .ok values := by
  unfold readWords64Order at observed ⊢
  cases rawRead : ((GrowRead.readSpan (⟨offset⟩ : Span (count*8))).run source).value with
  | error message => simp [rawRead,Bind.bind,Except.bind] at observed
  | ok raw =>
    rw [rawReplay raw rawRead]
    simpa only [rawRead] using observed

/-- Mapping and growth transport the interpreter's actual optional address check. -/
theorem hash_headerOffset_replay
    (growth : source.size ≤ target.size)
    (selectorEq : selector image.dynamic.rows tag = selector oldImage.dynamic.rows tag)
    (mapping : ∀ address offset,
      selector oldImage.dynamic.rows tag = .ok (some address) →
      mapped (segments oldImage.programs) address width = .ok offset →
      mapped (segments image.programs) address width = .ok offset)
    (observed : SelectedHash.headerOffset source.size oldImage tag width = .ok answer) :
    SelectedHash.headerOffset target.size image tag width = .ok answer := by
  have spec : Triple (SelectedHash.headerOffset source.size oldImage tag width) True
      (fun answer => SelectedHash.headerOffset target.size image tag width = .ok answer) (fun _ => True) := by
    vcgen [SelectedHash.headerOffset,SelectedHash.optionalAddress]
    · simp only [SelectedHash.headerOffset,SelectedHash.optionalAddress,selectorEq]
      simp_all [Bind.bind,Except.bind,Pure.pure,Except.pure]
    · rename_i selectorRead address someEq mappedRead checked bounded
      have freshMapped := mapping _ _ (selectorRead.trans (congrArg Except.ok someEq)) mappedRead
      have bound : offset+width ≤ source.size := by
        by_contra bad
        simp [require,bad] at bounded
      have larger : offset+width ≤ target.size := by omega
      simp only [SelectedHash.headerOffset,SelectedHash.optionalAddress,selectorEq,selectorRead,someEq,
        Bind.bind,Except.bind,freshMapped,require,decide_eq_true larger,ite_true,Pure.pure,Except.pure]
  exact spec.post_of_ok trivial observed

/-- Introduction rule for the SAME provenance-producing executable capture. -/
theorem hash_capture_of_reads
    (poolRead : SelectedHash.poolStart target image = .ok ())
    (selected : SelectedSymbols.select target image = .ok table)
    (cellsRead : SymbolObservation.readCells target image.order image.dynamic.pool.offset
      image.dynamic.pool.size table.offset table.count = .ok cells)
    (sysvRead : SelectedHash.readSysV cells.length target image = .ok sysv)
    (gnuRead : SelectedHash.readGNU cells.length target image = .ok gnu) :
    ∃ captured, SelectedHash.capture target image = .ok captured ∧
      captured.observation = ⟨image.order,cells.map SelectedSymbols.meaning,sysv,gnu⟩ ∧
      captured.table = table ∧ captured.cells = cells := by
  let captured : SelectedHash.Capture target image :=
    ⟨⟨image.order,cells.map SelectedSymbols.meaning,sysv,gnu⟩,
      table,cells,poolRead,selected,cellsRead,rfl,rfl,sysvRead,gnuRead⟩
  refine ⟨captured,?_,rfl,rfl,rfl⟩
  simp only [SelectedHash.capture,SharedLoadGeometry.attach_ok _ poolRead,
    Bind.bind,Except.bind,SharedLoadGeometry.attach_ok _ selected,
    SharedLoadGeometry.attach_ok _ cellsRead,SharedLoadGeometry.attach_ok _ sysvRead,
    SharedLoadGeometry.attach_ok _ gnuRead,Pure.pure,Except.pure]
  rfl

theorem hash_sysv_replay (before : DirectBoundary.Boundary source)
    (hashesEq : hashSpans source before = .ok hashes)
    (growth : source.size ≤ target.size) (order : image.order = before.image.order)
    (selectorEq : selector image.dynamic.rows 4 = selector before.image.dynamic.rows 4)
    (mapping : ∀ address width offset,
      (width = 8 ∨ ∃ oldOffset h, SelectedHash.readSysVHeader source before.image = .ok (some (oldOffset,h)) ∧
        width = 8+h.buckets.toNat*4+h.count.toNat*4) →
      selector before.image.dynamic.rows 4 = .ok (some address) →
      mapped (segments before.image.programs) address width = .ok offset →
      mapped (segments image.programs) address width = .ok offset)
    (spans : ∀ offset width, (offset,width) ∈ hashes → ∀ raw,
      ((GrowRead.readSpan (⟨offset⟩ : Span width)).run source).value = .ok raw →
      ((GrowRead.readSpan (⟨offset⟩ : Span width)).run target).value = .ok raw)
    (countEq : count = before.hash.symbols.length)
    (observed : SelectedHash.readSysV count source before.image = .ok answer) :
    SelectedHash.readSysV count target image = .ok answer := by
  have spec : Triple (SelectedHash.readSysV count source before.image) True
      (fun answer => SelectedHash.readSysV count target image = .ok answer) (fun _ => True) := by
    vcgen [SelectedHash.readSysV,SelectedHash.readSysVHeader,SelectedHash.sysvGeometry,
      SelectedHash.requiredAddress,SelectedHash.optionalAddress]
    · rename_i offsetRead noneEq
      have freshOffset := hash_headerOffset_replay growth selectorEq (fun a o => mapping a 8 o (Or.inl rfl)) (offsetRead.trans (congrArg Except.ok noneEq))
      simp only [SelectedHash.readSysV,SelectedHash.readSysVHeader,freshOffset,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
    · rename_i offsetRead headerOffset someEq wordsRead countUnit countRead selected selectorRead
        selectedEq mappedRead boundUnit bounded agreeUnit agreeRead bucketsRead chainsRead
      have oldOffset := offsetRead.trans (congrArg Except.ok someEq)
      have freshOffset := hash_headerOffset_replay growth selectorEq (fun a o => mapping a 8 o (Or.inl rfl)) oldOffset
      let h : SysVHeader := ⟨words[0]!,words[1]!⟩
      let geometry : SelectedHash.SysVGeometry := ⟨offset,offset+8,offset+8+h.buckets.toNat*4⟩
      have oldHeader : SelectedHash.readSysVHeader source before.image = .ok (some (headerOffset,h)) := by
        simp only [SelectedHash.readSysVHeader,oldOffset,wordsRead,Bind.bind,Except.bind,Pure.pure,Except.pure,h]
      have oldGeometry : SelectedHash.sysvGeometry count source.size before.image h = .ok geometry := by
        simp only [SelectedHash.sysvGeometry,SelectedHash.requiredAddress,SelectedHash.optionalAddress,
          h,countRead,selectorRead,selectedEq,mappedRead,bounded,Bind.bind,Except.bind,Pure.pure,Except.pure,geometry]
      have ranges := hashSpans_sysv hashesEq oldHeader (by simpa only [countEq] using oldGeometry)
      have freshWords := hash_words32_replay (spans _ _ (ranges (by simp [geometry,h]))) wordsRead
      have freshBuckets := hash_words32_replay (spans _ _ (ranges (by simp [geometry,h]))) bucketsRead
      have freshChains := hash_words32_replay (spans _ _ (ranges (by simp [geometry,h]))) chainsRead
      have freshMapped := mapping _ _ _ (Or.inr ⟨_,h,oldHeader,rfl⟩) (selectorRead.trans (congrArg Except.ok selectedEq)) mappedRead
      have bound : offset+(8+h.buckets.toNat*4+h.count.toNat*4) ≤ source.size := by
        by_contra bad
        have bad' : ¬ offset+(8+words[0]!.toNat*4+words[1]!.toNat*4) ≤ source.size := bad
        simp [require,bad'] at bounded
      have larger := Nat.le_trans bound growth
      have freshBounded : require (decide (offset+(8+h.buckets.toNat*4+h.count.toNat*4) ≤ target.size))
          "SysV payload outside target extent" = (Except.ok boundUnit : Except String PUnit) := by
        cases boundUnit
        simp only [require,decide_eq_true larger,ite_true,Pure.pure,Except.pure]
      have freshGeometry : SelectedHash.sysvGeometry count target.size image h = .ok geometry := by
        simp only [SelectedHash.sysvGeometry,SelectedHash.requiredAddress,SelectedHash.optionalAddress,
          h,countRead,selectorEq,selectorRead,selectedEq,freshMapped,freshBounded,
          Bind.bind,Except.bind,Pure.pure,Except.pure,geometry]
      dsimp only [h,geometry] at freshGeometry freshBuckets freshChains
      simp only [SelectedHash.readSysV,SelectedHash.readSysVHeader,freshOffset,order,freshWords,
        freshGeometry,agreeRead,freshBuckets,freshChains,Bind.bind,Except.bind,Pure.pure,Except.pure]

  exact spec.post_of_ok trivial observed

theorem hash_gnu_replay (before : DirectBoundary.Boundary source)
    (hashesEq : hashSpans source before = .ok hashes)
    (growth : source.size ≤ target.size) (order : image.order = before.image.order)
    (selectorEq : selector image.dynamic.rows 0x6ffffef5 = selector before.image.dynamic.rows 0x6ffffef5)
    (mapping : ∀ address width offset,
      (width = 16 ∨ ∃ oldOffset h, SelectedHash.readGNUHeader source before.image = .ok (some (oldOffset,h)) ∧
        width = 16+h.bloomCount.toNat*8+h.buckets.toNat*4+(count-h.first.toNat)*4) →
      selector before.image.dynamic.rows 0x6ffffef5 = .ok (some address) →
      mapped (segments before.image.programs) address width = .ok offset →
      mapped (segments image.programs) address width = .ok offset)
    (spans : ∀ offset width, (offset,width) ∈ hashes → ∀ raw,
      ((GrowRead.readSpan (⟨offset⟩ : Span width)).run source).value = .ok raw →
      ((GrowRead.readSpan (⟨offset⟩ : Span width)).run target).value = .ok raw)
    (countEq : count = before.hash.symbols.length)
    (observed : SelectedHash.readGNU count source before.image = .ok answer) :
    SelectedHash.readGNU count target image = .ok answer := by
  have spec : Triple (SelectedHash.readGNU count source before.image) True
      (fun answer => SelectedHash.readGNU count target image = .ok answer) (fun _ => True) := by
    vcgen [SelectedHash.readGNU,SelectedHash.readGNUHeader,SelectedHash.gnuGeometry,
      SelectedHash.requiredAddress,SelectedHash.optionalAddress]
    · rename_i offsetRead noneEq
      have freshOffset := hash_headerOffset_replay growth selectorEq (fun a o => mapping a 16 o (Or.inl rfl)) (offsetRead.trans (congrArg Except.ok noneEq))
      simp only [SelectedHash.readGNU,SelectedHash.readGNUHeader,freshOffset,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
    · rename_i offsetRead headerOffset someEq wordsRead firstUnit firstRead shiftUnit shiftRead bloomUnit bloomRead selected selectorRead
        selectedEq mappedRead boundUnit bounded agreeUnit agreeRead bloomPayloadRead bucketsRead chainsRead
      have oldOffset := offsetRead.trans (congrArg Except.ok someEq)
      have freshOffset := hash_headerOffset_replay growth selectorEq (fun a o => mapping a 16 o (Or.inl rfl)) oldOffset
      let h : GNUHeader := ⟨words[0]!,words[1]!,words[2]!,words[3]!⟩
      let geometry : SelectedHash.GNUGeometry := ⟨offset,offset+16,offset+16+h.bloomCount.toNat*8,offset+16+h.bloomCount.toNat*8+h.buckets.toNat*4,count-h.first.toNat⟩
      have oldHeader : SelectedHash.readGNUHeader source before.image = .ok (some (headerOffset,h)) := by
        simp only [SelectedHash.readGNUHeader,oldOffset,wordsRead,Bind.bind,Except.bind,Pure.pure,Except.pure,h]
      have oldGeometry : SelectedHash.gnuGeometry count source.size before.image h = .ok geometry := by
        simp only [SelectedHash.gnuGeometry,SelectedHash.requiredAddress,SelectedHash.optionalAddress,
          h,firstRead,shiftRead,bloomRead,selectorRead,selectedEq,mappedRead,bounded,Bind.bind,Except.bind,Pure.pure,Except.pure,geometry]
      have ranges := hashSpans_gnu hashesEq oldHeader (by simpa only [countEq] using oldGeometry)
      have freshWords := hash_words32_replay (spans _ _ (ranges (by simp [geometry,h]))) wordsRead
      have freshBloom := hash_words64_replay (spans _ _ (ranges (by simp [geometry,h]))) bloomPayloadRead
      have freshBuckets := hash_words32_replay (spans _ _ (ranges (by simp [geometry,h]))) bucketsRead
      have freshChains := hash_words32_replay (spans _ _ (ranges (by simp [geometry,h]))) chainsRead
      have freshMapped := mapping _ _ _ (Or.inr ⟨_,h,oldHeader,rfl⟩) (selectorRead.trans (congrArg Except.ok selectedEq)) mappedRead
      have bound : offset+(16+h.bloomCount.toNat*8+h.buckets.toNat*4+(count-h.first.toNat)*4) ≤ source.size := by
        by_contra bad
        have bad' : ¬ offset+(16+words[2]!.toNat*8+words[0]!.toNat*4+(count-words[1]!.toNat)*4) ≤ source.size := bad
        simp [require,bad'] at bounded
      have larger := Nat.le_trans bound growth
      have freshBounded : require (decide (offset+(16+h.bloomCount.toNat*8+h.buckets.toNat*4+(count-h.first.toNat)*4) ≤ target.size))
          "GNU payload outside target extent" = (Except.ok boundUnit : Except String PUnit) := by
        cases boundUnit
        simp only [require,decide_eq_true larger,ite_true,Pure.pure,Except.pure]
      have freshGeometry : SelectedHash.gnuGeometry count target.size image h = .ok geometry := by
        simp only [SelectedHash.gnuGeometry,SelectedHash.requiredAddress,SelectedHash.optionalAddress,
          h,firstRead,shiftRead,bloomRead,selectorEq,selectorRead,selectedEq,freshMapped,freshBounded,
          Bind.bind,Except.bind,Pure.pure,Except.pure,geometry]
      dsimp only [h,geometry] at freshGeometry freshBloom freshBuckets freshChains
      simp only [SelectedHash.readGNU,SelectedHash.readGNUHeader,freshOffset,order,freshWords,
        freshGeometry,agreeRead,freshBloom,freshBuckets,freshChains,Bind.bind,Except.bind,Pure.pure,Except.pure]

  exact spec.post_of_ok trivial observed

end ElfDenotation.UsefulConstruction
