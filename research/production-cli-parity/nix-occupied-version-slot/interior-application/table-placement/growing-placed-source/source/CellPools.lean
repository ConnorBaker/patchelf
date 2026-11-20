import CellAcquire
import LicensedNames
import DerivedEffects
open Patchelf.Elf Patchelf.Elf.ClassView FixedOrigin.GrowingNames.Transport
namespace FixedOrigin.GrowingNames.SymbolTrace.Licensed

private def cells (keep : Version.KeptNames old new) (xs ys : Array (Cell f))
    (right : ∀ b ∈ ys, b.pool = new.bytes) : E (PLift (ys.map Cell.value = xs.map Cell.value)) := do
  let ⟨all⟩ ← collect (P := fun a b : Cell f => b.value = a.value) xs.toList ys.toList fun i hx hy => do
    let a := xs.toList[i]
    let b := ys.toList[i]
    let source ← Version.oldPool keep a.pool
    have license : Version.KeptNames ⟨a.pool⟩ ⟨b.pool⟩ := by
      rw [right b (by simp [b])]; exact source
    let ⟨eq⟩ ← symbolNames f a.table a.pool b.table b.pool license
    return ⟨Except.ok.inj (b.seen.symm.trans (eq.trans a.seen))⟩
  return ⟨Array.toList_inj.mp (by simpa using all.mapped (f := Cell.value) (g := Cell.value) (fun _ _ h => h))⟩

private theorem mapAlong {xs : List α} {ys : List β} {fa : α → γ} {fb : β → δ}
    {P : γ → δ → Prop} (h : Along (fun a b => P (fa a) (fb b)) xs ys) :
    Along P (xs.map fa) (ys.map fb) := by
  refine ⟨by simpa using h.1,?_⟩
  intro i hx hy
  simpa only [List.getElem_map] using h.2 i (by simpa using hx) (by simpa using hy)

def allLinked (p : Version.PoolOrigin dst new) (v : View)
    (s : Source f q) (known : ∀ c ∈ s.symbols, CellOrigins.Linked v (actual v f dst) c) :
    E (PLift (∀ c ∈ s.symbols, c.pool = new.bytes)) := do
  let ⟨tags⟩ ← guard (∀ i : Fin v.sections.size, v.sections[i].kind = 11 →
    (v.sections[v.sections[i].link]?.map Section.file) = some p.span) "independent DYNSYM sh_link"
  return ⟨by
    intro c h
    obtain ⟨sec,mem,sym,tab,lk,read⟩ := known c h
    obtain ⟨i,hi,ix⟩ := Array.mem_iff_getElem.mp mem
    have link := tags ⟨i,hi⟩ (ix ▸ sym)
    simp only [Fin.getElem_fin,ix,lk,Option.map_some,Option.some.injEq] at link
    change Except.ok (ε:=String) (tab.file.bytes dst) = .ok c.pool at read
    exact (Except.ok.inj read).symm.trans (link ▸ p.bytes)⟩

private def pairSources (keep : Version.KeptNames old new) (s : Source f p) (t : Source f q) (v w : View)
    (pool : Version.PoolOrigin dst new)
    (registered : (∀ c ∈ t.symbols, CellOrigins.Linked w (actual w f dst) c) ∧
      (∀ r ∈ t.linked, CellOrigins.sharing r) ∧ ∀ m ∈ t.worlds, ∀ r ∈ m.2, CellOrigins.sharing r)
    (given : Pools (t.value w) new.bytes) : E (PLift (Symbols (s.value v) (t.value w))) := do
  let ⟨typed⟩ ← allLinked pool w t registered.1
  let ⟨globals⟩ ← cells keep s.symbols t.symbols typed
  let ⟨links⟩ ← collect (P := fun a b => (Role.value b).symbols = (Role.value a).symbols)
    s.linked.toList t.linked.toList fun i hx hy => do
      let r := t.linked.toList[i]
      have mem : r ∈ t.linked := by simp [r]
      have same := given.1 r.value (Array.mem_map_of_mem mem)
      cells keep s.linked.toList[i].symbols r.symbols fun c hc => (registered.2.1 r mem c hc).trans same
  let ⟨worlds⟩ ← collect (P := fun a b =>
      Along (fun x y => (Role.value y).symbols = (Role.value x).symbols) a.2 b.2)
    s.worlds t.worlds fun i hx hy => collect s.worlds[i].2 t.worlds[i].2 fun j ha hb => do
      let world := t.worlds[i]
      let r := world.2[j]
      have mw : world ∈ t.worlds := List.getElem_mem hy
      have mr : r ∈ world.2 := List.getElem_mem hb
      have same := given.2 (world.1,world.2.map Role.value) (List.mem_map_of_mem mw) r.value (List.mem_map_of_mem mr)
      cells keep s.worlds[i].2[j].symbols r.symbols fun c hc => (registered.2.2 world mw r mr c hc).trans same
  return ⟨globals,by
    simpa only [Source.value,Array.toList_map] using mapAlong (fa := Role.value) (fb := Role.value)
      (P := fun x y : PathNameRole => y.symbols = x.symbols) links,by
    apply mapAlong
    refine ⟨worlds.1,?_⟩
    intro i hx hy
    exact mapAlong (fa := Role.value) (fb := Role.value) (P := fun x y : PathNameRole => y.symbols=x.symbols) (worlds.2 i hx hy)⟩

def compare (keep : Version.KeptNames old new) (pool : Version.PoolOrigin dst new)
    (x : Observation src s) (y : Observation dst t) (registered : Origins y)
    (given : Pools t new.bytes) : E (PLift (Symbols s t)) := by
  rcases x with ⟨f,v,p,a,pa,_⟩
  rcases y with ⟨g,w,q,b,pb,_⟩
  if fmt : f=g then
    subst g
    subst s; subst t
    exact pairSources keep a b v w pool registered given
  else exact .error "symbol table format changed"
end FixedOrigin.GrowingNames.SymbolTrace.Licensed
#print axioms FixedOrigin.GrowingNames.SymbolTrace.Licensed.compare
