import Patchelf.Elf.MappedPathSet
namespace Patchelf.Elf.ClassView.MappedPathSet
def originalVersionResources (src : ByteArray) (source : PathNameSource) :
    Except String (List Span) := do
  let mut reads := (← PathVersionNeeds.sectionsWith versionNameSpans src source.view).flatten.flatten
  for (_,roles) in source.worlds do
    for role in roles do
      let entries ← MappedRequirements.demandRows source.view src role.layers role.rows role.pool
      let mut spans := []
      if !entries.isEmpty then
        let addr ← dynamicValue role.rows 5 "ambiguous pool" "missing pool"
        let pool ← source.view.runtimeOrigin (some role.layers) src addr role.pool.size
        for e in entries do
          reads := versionNameSpans pool e.providerIndex e.provider e.occurrences ++ reads
          spans := e.reads ++ spans
      if role.rows.any (·.1 == 0x6ffffff0) then
        let addr ← dynamicValue role.rows 0x6ffffff0 "ambiguous VERSYM" "missing VERSYM"
        let count := role.symbols.foldl (fun n syms => max n syms.size) 0
        let _ ← source.view.runtimeBytes (some role.layers) src addr (count*2)
        spans := ⟨addr,count*2⟩::spans
      for span in spans do
        for j in [:span.len] do
          if let some off ← initialOffset role.layers src.size (span.pos+j) then
            reads := ⟨off,1⟩::reads
  return reads

private theorem mapIf (p : Prop) [Decidable p] (f : α → β) (yes no : Except String α) :
    (f <$> (if p then yes else no)) = (if p then f <$> yes else f <$> no) := by split <;> rfl

theorem sameVersionResources (src : ByteArray) (s : PathNameSource) :
    originalVersionResources src s = versionResources src s := by
  simp [originalVersionResources, versionResources, versionRoleReads, mapIf]
  repeat' first | rfl | funext x | (congr 1)
end Patchelf.Elf.ClassView.MappedPathSet
#print axioms Patchelf.Elf.ClassView.MappedPathSet.sameVersionResources
