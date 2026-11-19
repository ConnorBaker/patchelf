import Rows
namespace ElfDenotation.Growth.FormatSpec
/-- Exact header meaning through the existing shared field-width declaration.
    ELF ident remains raw information represented by its reversible scalar. -/
structure HeaderValues (cls : Class) where
  ident : Fin (256^16)
  kind : Fin (256^2)
  machine : Fin (256^2)
  version : Fin (256^4)
  entry : Word cls
  phoff : Word cls
  shoff : Word cls
  flags : Fin (256^4)
  ehsize : Fin (256^2)
  phentsize : Fin (256^2)
  phnum : Fin (256^2)
  shentsize : Fin (256^2)
  shnum : Fin (256^2)
  shstrndx : Fin (256^2)

def headerValuesEquiv (cls : Class) : Schema.Values (header cls) ≃ HeaderValues cls := by
  cases cls <;> exact
    { toFun := fun ⟨ident,kind,machine,version,entry,phoff,shoff,flags,ehsize,phentsize,phnum,shentsize,shnum,shstrndx,_⟩ => ⟨ident,kind,machine,version,entry,phoff,shoff,flags,ehsize,phentsize,phnum,shentsize,shnum,shstrndx⟩
      invFun := fun f => ⟨f.ident,f.kind,f.machine,f.version,f.entry,f.phoff,f.shoff,f.flags,f.ehsize,f.phentsize,f.phnum,f.shentsize,f.shnum,f.shstrndx,⟨⟩⟩
      left_inv := by rintro ⟨ident,kind,machine,version,entry,phoff,shoff,flags,ehsize,phentsize,phnum,shentsize,shnum,shstrndx,⟨⟩⟩; rfl
      right_inv := by intro f; cases f; rfl }

def headerInterpret (format : Format) :
    (Fin (rowSize (header format.cls)) → UInt8) ≃ HeaderValues format.cls :=
  (Schema.interpret format.order (header format.cls)).trans (headerValuesEquiv format.cls)

def readHeader (format : Format) (base : Nat := 0) : GrowRead (HeaderValues format.cls) := do
  let row ← Schema.readRow format.order (header format.cls) base
  return headerValuesEquiv format.cls row

theorem readHeader_update (format : Format) (source : Buffer)
    (span : Span (rowSize (header format.cls))) (fits : span.Fits source)
    (values : HeaderValues format.cls) :
    ((readHeader format span.offset).run
      (span.update source fits ((headerInterpret format).symm values))).value = .ok values := by
  simp only [readHeader,GrowRead.value_bind,headerInterpret,Equiv.symm_trans_apply]
  rw [Schema.readRow_update]
  change Except.ok ((headerValuesEquiv format.cls) ((headerValuesEquiv format.cls).symm values)) = _
  rw [Equiv.apply_symm_apply]
#print axioms readHeader_update
end ElfDenotation.Growth.FormatSpec
