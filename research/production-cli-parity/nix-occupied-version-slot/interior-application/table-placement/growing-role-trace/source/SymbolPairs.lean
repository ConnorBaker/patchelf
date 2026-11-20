import TraceCapture
import SymbolGrowth
import CollectRoles
open Patchelf.Elf Patchelf.Elf.ClassView FixedOrigin.GrowingNames.Transport
namespace FixedOrigin.GrowingNames.SymbolTrace
private def cells (text : ByteArray) (lo : Nat) (xs ys : Array (Cell f)) :
    E (PLift (ys.map Cell.value = xs.map Cell.value)) := do
  let ⟨all⟩ ← collect (P := fun a b : Cell f => b.value = a.value) xs.toList ys.toList fun i hx hy => do
    let a := xs.toList[i]
    let b := ys.toList[i]
    let some old := (StringTable.mk a.pool).lookup lo | throw "missing original RUNPATH spelling"
    let hi := lo+old.size
    let ⟨long⟩ ← guard (hi-lo < text.size) "new RUNPATH fits"
    let ⟨shape⟩ ← guard (b.pool = ((rewritePathRange a.pool lo hi text ++ text).push 0)) "expected appended pool"
    let ⟨same⟩ ← symbolGrowth f a.table a.pool b.table text lo hi (by omega) long
    have eq : StoredRunpath.names f b.table b.pool = StoredRunpath.names f a.table a.pool := shape ▸ same
    return ⟨Except.ok.inj (b.seen.symm.trans (eq.trans a.seen))⟩
  return ⟨Array.toList_inj.mp (by simpa using all.mapped (f := Cell.value) (g := Cell.value) (fun _ _ h => h))⟩

private theorem mapAlong {xs : List α} {ys : List β} {fa : α → γ} {fb : β → δ}
    {P : γ → δ → Prop} (h : Along (fun a b => P (fa a) (fb b)) xs ys) :
    Along P (xs.map fa) (ys.map fb) := by
  refine ⟨by simpa using h.1,?_⟩
  intro i hx hy
  simpa only [List.getElem_map] using h.2 i (by simpa using hx) (by simpa using hy)

private def matchSources (text : ByteArray) (lo : Nat) (s : Source f p) (t : Source f q) (v w : View) :
    E (PLift (Symbols (s.value v) (t.value w))) := do
  let ⟨globals⟩ ← cells text lo s.symbols t.symbols
  let ⟨links⟩ ← collect (P := fun a b => (Role.value b).symbols = (Role.value a).symbols)
    s.linked.toList t.linked.toList fun i hx hy => cells text lo s.linked.toList[i].symbols t.linked.toList[i].symbols
  let ⟨worlds⟩ ← collect (P := fun a b =>
      Along (fun x y => (Role.value y).symbols = (Role.value x).symbols) a.2 b.2)
    s.worlds t.worlds fun i hx hy => collect s.worlds[i].2 t.worlds[i].2 fun j ha hb =>
      cells text lo s.worlds[i].2[j].symbols t.worlds[i].2[j].symbols
  return ⟨globals,by
    simpa only [Source.value,Array.toList_map] using mapAlong (fa := Role.value) (fb := Role.value)
      (P := fun x y : PathNameRole => y.symbols = x.symbols) links,by
    apply mapAlong
    refine ⟨worlds.1,?_⟩
    intro i hx hy
    exact mapAlong (fa := Role.value) (fb := Role.value) (P := fun x y : PathNameRole => y.symbols=x.symbols) (worlds.2 i hx hy)⟩

def fromObservations (text : ByteArray) (lo : Nat) (x : Observation src s) (y : Observation dst t) :
    E (PLift (Symbols s t)) := by
  rcases x with ⟨f,v,p,a,pa,_⟩
  rcases y with ⟨g,w,q,b,pb,_⟩
  if fmt : f=g then
    subst g
    exact pa ▸ pb ▸ matchSources text lo a b v w
  else exact .error "symbol table format changed"
end FixedOrigin.GrowingNames.SymbolTrace
#print axioms FixedOrigin.GrowingNames.SymbolTrace.fromObservations
