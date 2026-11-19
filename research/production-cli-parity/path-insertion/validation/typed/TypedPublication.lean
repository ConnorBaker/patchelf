import TypedPayload
import Bound
namespace Patchelf.Research.ProductionInsertion
open Elf CLI ProductionRemoval
namespace PayloadRows
variable {e f : ElfFile} {g : Growth e} {p q : StringTable} {a b : Array DynEntry}

/-- The fields needed from the two rewritten tables, beyond the payload
correspondence. The actual encoder does not reserialize the remaining rows. -/
structure Placement (w : PayloadRows e f g q b) : Prop where
  flags : ∀ i : Fin e.sections.size, (f.sections[i.val]'(by have := w.ns; have := i.isLt; omega)).flags = e.sections[i].flags
  offsets : ∀ i : Fin e.sections.size, (f.sections[i.val]'(by have := w.ns; have := i.isLt; omega)).offset =
    if i=g.pool then ⟨g.pos⟩ else e.sections[i].offset
  ph : ∀ j : Fin e.phdrs.size, (f.phdrs[j.val]'(by have := w.np; have := j.isLt; omega)) =
    { e.phdrs[j] with
      filesz := ⟨e.phdrs[j].filesz.val + (if j=g.owner then g.extra else 0)⟩,
      memsz := ⟨e.phdrs[j].memsz.val + (if j=g.owner then g.extra else 0)⟩ }

theorem geometry (r : Roles e g p a) (w : PayloadRows e f g q b) (layout : Placement w)
    (ds : q.bytes.size = p.bytes.size + g.requestBytes + 1) (dy : b.size = a.size+1) :
    EmittedGeometry e f g := by
  refine ⟨⟨w.ns,w.np,?_,layout.ph⟩,congrArg ElfHeader.shoff w.header,names r w _⟩
  intro i
  have output := w.content i
  simp only [Growth.rangeAfter,Growth.range]
  rw [layout.flags i,layout.offsets i]
  by_cases pool : i = g.pool
  · subst i
    simp only [ite_true] at output ⊢
    simp only [Section.type,Section.encodedSize,Growth.poolSize,output,r.poolContent,ds]
    rfl
  · simp only [if_neg pool] at output ⊢
    by_cases dyn : i = g.dynamic
    · subst i
      simp only [ite_true] at output ⊢
      simp only [Section.type,Section.encodedSize,output,r.dynContent,dy,Layout.dynEntrySize,Nat.add_mul]
      rfl
    · simp only [if_neg dyn] at output ⊢
      simp only [Section.type,Section.encodedSize,output]

end PayloadRows

/-- Public class-path publication using the pre-validation typed reconstruction
of the actual ordinary parser. No ordinary or strict target parse is supplied. -/
theorem publish_typed (src dst : ByteArray) (s : String) (dest : Option String) (files : Array String)
    (opts : Options) (path : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁) (h : ElfHeader)
    (header : Parse.parseHeader src = .ok h) (dstHeader : Parse.parseHeader dst = .ok h)
    (g : Growth (sourceFile src h)) (p : StringTable) (a b : Array DynEntry)
    (roles : Roles (sourceFile src h) g p a)
    (resources : SourceGeometry (sourceFile src h) g)
    (w : PayloadRows (sourceFile src h) (sourceFile dst h) g (p.append s).1 b)
    (layout : w.Placement) (own : PayloadRows.Entries b (p.append s).1)
    (len : g.requestBytes = s.toUTF8.size) (dy : b.size = a.size+1)
    (candidate : ClassView.setClassPath src s.toUTF8 opts.forceRpath none (opts.pageSize.getD 4096) false = .ok dst) :
    flagFile (request s dest files) opts path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishFlagFile (request s dest files) opts path src dst) w₁ := by
  let size := StringTable.append_size p s
  have longer : p.bytes.size ≤ (p.append s).1.bytes.size := by omega
  have valid := PayloadRows.valid roles w resources.loadable.toIsValid own (StringTable.append_wellFormed p s) longer
  exact publish_with_geometry src dst s dest files opts path w₀ w₁ read _ _
    (parsed_source src h header resources.loadable.toIsValid) (parsed_source dst h dstHeader valid)
    g resources (PayloadRows.geometry roles w layout (by simpa only [len] using size) dy) candidate

end Patchelf.Research.ProductionInsertion
