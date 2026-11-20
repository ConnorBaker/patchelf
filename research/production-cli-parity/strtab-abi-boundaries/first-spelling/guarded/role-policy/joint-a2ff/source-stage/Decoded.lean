import FirstDynamic
open Patchelf.Elf Patchelf.Elf.Adapter
namespace FirstStage

theorem noNameSymbol (ds : StringSection) (s : Symbol) (zero : s.st_name = 0) :
    ∃ symbol, symbolSectionOf ds #[s] = .ok symbol := by
  obtain ⟨ts,ht⟩ : ∃ ts, typedSymOfByteSymbol ds 0 s = .ok ts := by
    unfold typedSymOfByteSymbol
    simp [zero]
  unfold symbolSectionOf
  rw [show #[s] = [s].toArray from rfl,List.mapIdxM_toArray]
  simp [List.mapIdxM,List.mapIdxM.go,ht,Bind.bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

theorem original_decodes (e : ElfFile) (s : Symbol) (xs : List DynEntry) (z : UInt64)
    (dyn : e.dynamic = some (xs.toArray.push ⟨.null,z⟩))
    (tags : ∀ d ∈ xs, passive d.tag) (sym : e.dynsym = some #[s]) (zero : s.st_name = 0) :
    ∃ v, ofElfFile e = .ok v ∧ v.dynstr = mkStringSectionOpt e.dynstr ∧
      v.dynamic = some (DynamicSection.empty v.dynstr) := by
  obtain ⟨symbols,valid⟩ := noNameSymbol (mkStringSectionOpt e.dynstr) s zero
  simp only [ofElfFile,sym,valid,dyn,parses_pathless _ xs tags z,Bind.bind,Except.bind]
  exact ⟨_,rfl,rfl,rfl⟩
end FirstStage
#print axioms FirstStage.original_decodes
