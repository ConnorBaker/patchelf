import RelocationNames
namespace ElfDenotation.RelocationNames
open Growth LocalRoles SymbolObservation RuntimeSymbolBindings TypedRelocations

def readDemands (src : Buffer) (input : Input) (sym : Symbols)
    (rows : List (TypedRelocations.Row .rela)) : Except String (List Demand) :=
  rows.mapM fun row => readDemand src input sym row.rawSymbol.toNat

structure Plan (src : Buffer) where
  roles : RuntimeRoles.View src
  input : Input
  sym : Symbols
  main : List Demand
  plt : List Demand
  profile : supported roles.entries = true
  inputRead : readInput src = .ok input
  symbolsRead : symbols src input = .ok sym
  mainRead : readDemands src input sym (mainRows roles) = .ok main
  pltRead : readDemands src input sym (pltRows roles) = .ok plt

def prepare (src : Buffer) : Except String (Plan src) := do
  let roles ← RuntimeRoles.capture src
  if good : supported roles.entries then
    let ⟨input,hi⟩ ← MonadAttach.attach (readInput src)
    let ⟨sym,hs⟩ ← MonadAttach.attach (symbols src input)
    let ⟨main,hm⟩ ← MonadAttach.attach (readDemands src input sym (mainRows roles))
    let ⟨plt,hp⟩ ← MonadAttach.attach (readDemands src input sym (pltRows roles))
    return @Plan.mk src roles input sym main plt good hi hs hm hp
  else throw "REL/RELR/packed relocations outside supported profile"

def rangeClear (r : RuntimeRoles.Range src order programs role) (writes : List (Nat × Nat)) : Bool :=
  writes.all fun w => decide (RuntimeTrailingRemoval.Apart r.extent.offset r.extent.size w.1 w.2)

def clear (p : Plan src) (writes : List (Nat × Nat)) : Bool :=
  p.roles.main.toList.all (fun r => rangeClear r writes) &&
  p.roles.plt.toList.all (fun r => rangeClear r writes) &&
  demandsClear p.sym (p.main++p.plt) writes

/-- Check source observation footprints before running either real branch. -/
def qualifies (src : Buffer) (writes : List (Nat × Nat)) : Except String Unit := do
  let p ← prepare src
  require (clear p writes) "RUNPATH writes overlap relocation-referenced symbol observation"
end ElfDenotation.RelocationNames
