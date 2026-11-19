import Bound

namespace Patchelf.Research.ProductionRemoval
open Elf CLI

abbrev removal : FlagArgs := { flags := ["--remove-rpath"] }

theorem removal_dispatch (st : FlagFileState) (opts : Options)
    (source : ((st.parsed.elf.findIdxByName ".dynamic".toUTF8).bind
      (st.parsed.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS) = false)
    (texts : List ByteArray) (paths : List ByteArray)
    (runpath : flagDynStrings st.parsed.elf .runpath = pure texts)
    (rpath : flagDynStrings st.parsed.elf .rpath = pure paths)
    (present : (texts.getLast?.orElse fun _ => paths.getLast?).isSome = true)
    (absent : st.parsed.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none) :
    (flagRunActions removal opts).run st =
      (flagStep (compactDynamicRows st.bytes st.parsed.elf (pure ·.isRpathish)) .path).run st := by
  have yes : removal.has "--remove-rpath" = true := rfl
  have no (s : String) (hne : s ≠ "--remove-rpath") : removal.has s = false := by
    simp [FlagArgs.has,hne]
  have val (s : String) : removal.value s = none := rfl
  have strs (s : String) : removal.strings s = [] := by simp [FlagArgs.strings]
  have pureIO {α β : Type} (a : α) (f : α → IO β) :
      (pure a >>= f : IO β) = f a := rfl
  have liftRun {α : Type} (x : IO α) (s : FlagFileState) :
      (liftM x : FlagRun α).run s = (x >>= fun a => pure (a,s)) := rfl
  have rm (s : FlagFileState) : removeNeededMany s.bytes s.parsed.elf [] = .ok .silent := rfl
  have clear (s : FlagFileState) : clearVersionsMany s.bytes s.parsed.elf [] = .ok .silent := rfl
  have step (s : FlagFileState) : (flagStep (.ok .silent) .clearVersion).run s = pure ((),s) := rfl
  have last (xs : List ByteArray) (s : FlagFileState) :
      (((fun x => x.getLast?) <$> (liftM (pure xs : IO _) : FlagRun _))).run s =
        pure (xs.getLast?,s) := rfl
  simp only [flagRunActions,yes,val,strs,no "--print-interpreter" (by decide),
    no "--print-os-abi" (by decide),
    no "--print-soname" (by decide),
    no "--print-rpath" (by decide),
    no "--shrink-rpath" (by decide),
    no "--print-execstack" (by decide),
    no "--clear-execstack" (by decide),
    no "--set-execstack" (by decide),
    no "--print-needed" (by decide),
    no "--no-default-lib" (by decide),
    no "--add-debug-tag" (by decide),
    no "--build-resolution-cache" (by decide),
    no "--rename-dynamic-symbols" (by decide),
    Bool.false_eq_true, if_false, Option.isSome_none, Bool.or_false,
    Bool.or_true, Bool.and_false, Option.orElse_none,
    List.isEmpty_nil, Bool.not_true, ite_true]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, last, liftRun,
    pureIO, source, Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false,
    if_true, runpath, rpath, flag_cache_absent st absent, present, rm, clear, step,
    Except.mapError,IO.ofExcept]
  generalize (flagStep _ _).run st = action
  funext w
  change (EST.bind action _) w = action w
  unfold EST.bind
  cases action w <;> rfl

/-- The path condition that selects the real compactor follows from the actual
source-selected rows, path text lookup and absence of the on-disk cache. -/
theorem prepared_removal (st : FlagFileState) (opts : Options)
    (eligible : ((st.parsed.elf.findIdxByName ".dynamic".toUTF8).bind
      (st.parsed.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS) = false)
    (preRows : Array DynEntry) (path stop : DynEntry)
    (rows : st.parsed.elf.dynamic = some ((preRows.push path).push stop))
    (only : ∀ r ∈ preRows.toList, r.tag ≠ .rpath ∧ r.tag ≠ .runpath)
    (isPath : path.tag = .rpath ∨ path.tag = .runpath)
    (isStop : stop.tag = .null) (ds : StringTable) (pool : st.parsed.elf.dynstr = some ds)
    (text : ByteArray) (lookup : ds.lookup path.value.toNat = some text)
    (absent : st.parsed.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none) :
    (flagRunActions removal opts).run st =
      (flagStep (compactDynamicRows st.bytes st.parsed.elf (pure ·.isRpathish)) .path).run st := by
  obtain ⟨found, missing⟩ := flag_path_strings _ preRows path stop rows only isPath isStop ds pool text lookup
  rcases isPath with r | r
  · rw [r] at found missing
    exact removal_dispatch st opts eligible [] [text] (missing _ (Or.inr rfl) (by decide)) found rfl absent
  · rw [r] at found missing
    exact removal_dispatch st opts eligible [text] [] found (missing _ (Or.inl rfl) (by decide)) rfl absent

/-- The integrated source-to-intermediate result. The validated post-write step is
the literal remaining public continuation; no assumption requires that it succeeds. -/
theorem removal_to_step (st : FlagFileState) (opts : Options) (h : ElfHeader)
    (header : Parse.parseHeader st.bytes = .ok h)
    (bound : st.parsed.elf = sourceFile st.bytes h)
    (i : Nat) (sh : SectionHeader) (p : ProgramHeader)
    (selected : st.parsed.elf.dynamicIdx = some i)
    (decl : (Decode.decodeShdrs st.bytes h.shoff.val h.shnum.toNat)[i]? = some sh)
    (kind : sh.type = Layout.ShType.SHT_DYNAMIC)
    (ph : st.parsed.elf.phdrs.find? (·.type == Layout.PhType.PT_DYNAMIC) = some p)
    (agree : st.parsed.elf.ptDynamicAgreement)
    (preRows : Array DynEntry) (path stop : DynEntry)
    (shape : Decode.decodeDynamic st.bytes sh.offset.val (sh.size.val/16) =
      (preRows.push path).push stop)
    (only : ∀ r ∈ preRows.toList, r.tag ≠ .null ∧ r.tag ≠ .rpath ∧ r.tag ≠ .runpath)
    (isPath : path.tag = .rpath ∨ path.tag = .runpath)
    (isStop : stop.tag = .null)
    (fit : sh.offset.val+preRows.size*16+16 ≤ st.bytes.size)
    (room : preRows.size < p.filesz.val/16)
    (eligible : ((st.parsed.elf.findIdxByName ".dynamic".toUTF8).bind
      (st.parsed.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS) = false)
    (ds : StringTable) (pool : st.parsed.elf.dynstr = some ds)
    (text : ByteArray) (lookup : ds.lookup path.value.toNat = some text)
    (absent : st.parsed.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none) :
    ∃ out, parse st.bytes = .ok st.parsed ∧
      (flagRunActions removal opts).run st = (flagStep (.ok (.bytes out)) .path).run st ∧
      Decode.decodeDynamic out p.offset.val (p.filesz.val/16) = preRows.push ⟨.null,0⟩ ∧
      out.size = st.bytes.size ∧
      ∀ r, r<st.bytes.size → (r < p.offset.val+preRows.size*16 ∨ p.offset.val+preRows.size*16+16 ≤ r) →
        Reader.readU8 out r = Reader.readU8 st.bytes r := by
  have valid := bound ▸ st.parsed.isValid
  have src : parse st.bytes = .ok st.parsed := (parsed_source _ h header valid).trans (by
    congr 1
    generalize eq : st.parsed = q at bound ⊢
    cases q
    congr
    exact bound.symm)
  obtain ⟨pe,out,parsed,rows,_,res,extent,meaning,frame⟩ :=
    parsed_compaction st.bytes h header valid i sh p preRows.size (bound ▸ selected) decl kind
      (bound ▸ ph) (bound ▸ agree) fit room _ shape (by simp)
      (fun j hj => by
        obtain ⟨live,r,n⟩ := only preRows[j] (by simp)
        simpa [Array.getElem_push, hj, (show j < preRows.size+1 by omega),DynEntry.isRpathish,r,n] using live)
      (by rw [Array.getElem_push_lt (by simp), Array.getElem_push_eq]
          simpa [DynEntry.isRpathish] using isPath)
      (by simpa [Array.getElem_push] using isStop)
  rw [src] at parsed
  cases Except.ok.inj parsed
  have dispatch := prepared_removal st opts eligible preRows path stop rows
    (fun r hr => (only r hr).2) isPath isStop ds pool text lookup absent
  rw [res] at dispatch
  exact ⟨out,src,dispatch,by simpa [Array.extract_push_of_le (by simp : preRows.size ≤ (preRows.push path).size), Array.extract_push_of_le (Nat.le_refl _)] using meaning,extent,frame⟩

#print axioms removal
#print axioms removal_dispatch
#print axioms prepared_removal
#print axioms removal_to_step

end Patchelf.Research.ProductionRemoval
