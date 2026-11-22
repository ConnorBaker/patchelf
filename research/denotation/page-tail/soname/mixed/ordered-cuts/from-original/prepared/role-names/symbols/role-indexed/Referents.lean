import SymbolShape
open Patchelf Elf ClassView MappedPathSet PoolSource I386Image FixedOrigin.GrowingNames
namespace OrdinaryNames
private def lookupGroup (s : PathNameSource) (key : Site) : Option DeclaredSymbolNames := do
  let some (w,i) := key | return s.symbols
  let ctx ← s.worlds[w]?
  let r ← ctx.2[i]?
  return r.symbols

def entry (s : PathNameSource) (k : Site) (i : Nat) := (lookupGroup s k).bind (·[i]?)
private theorem complete (xs : Vector) : byCount xs xs.size=xs := by
  apply Array.ext (by simp [byCount])
  intro i _ hi
  simp [byCount,Array.getElem?_eq_getElem hi]

def checkEntry (s : PathNameSource) (k : Site) (i : Nat) (f : Format) (table pool : ByteArray) :
    PoolSource.E {ns // StoredRunpath.names f table pool=.ok ns ∧ entry s k i=some ns} := do
  let ⟨old,ori⟩ ← StoredNeeded.stored (entry s k i)
  let ⟨n⟩ ← demand (table.size/f.symbol.size=old.size) "symbol table length differs from its original role"
  let ⟨seen⟩ ← tableNames old f table pool
  return ⟨old,by simpa only [n,complete] using seen,ori⟩

def shape (s : PathNameSource) := (s.symbols.size,s.worlds.map fun (p,rs) => (p,rs.map fun (r : PathNameRole) => r.symbols.size))
private theorem groupEq (xs ys : DeclaredSymbolNames) (n : xs.size=ys.size)
    (h : On xs.toList (fun i ns => ys[i]?=some ns)) : xs=ys := by
  apply Array.toList_inj.mp
  simpa using mapEq (xs:=xs.toList) (ys:=ys.toList) id id (by simpa using n) (by simpa [On] using h)

theorem shapes (s t : PathNameSource) (g : Groups (fun k i xs => entry s k i=some xs) t) (h : shape t=shape s) :
    t.meaning.symbols=s.meaning.symbols := by
  apply Prod.ext
  · exact groupEq t.symbols s.symbols (congrArg Prod.fst h) g.1
  · have worlds := congrArg Prod.snd h
    have len : t.worlds.length=s.worlds.length := by simpa [shape] using congrArg List.length worlds
    apply mapEq _ _ len
    intro i w hw
    have hi := (List.getElem?_eq_some_iff.mp hw).choose
    have ok : i<s.worlds.length := len ▸ hi
    have orig := List.getElem?_eq_getElem ok
    have matched := congrArg (fun l => l[i]?) worlds
    simp only [shape,List.getElem?_map,hw,orig,Option.map_some] at matched ⊢
    rcases w with ⟨p,rs⟩
    generalize ho : s.worlds[i]=world at matched orig ⊢
    obtain ⟨p',rs'⟩ := world
    have fields := Prod.mk.inj (Option.some.inj matched)
    apply congrArg some
    refine Prod.ext ?_ ?_
    · exact fields.1.symm
    symm
    apply mapEq _ _ (by simpa using congrArg List.length fields.2)
    intro j role hr
    have hj := (List.getElem?_eq_some_iff.mp hr).choose
    have lent : rs.length=rs'.length := by simpa using congrArg List.length fields.2
    have okj : j<rs'.length := lent ▸ hj
    have original := List.getElem?_eq_getElem okj
    have count := congrArg (fun l => l[j]?) fields.2
    simp only [List.getElem?_map,hr,original,Option.map_some] at count ⊢
    apply congrArg some
    symm
    apply groupEq _ _ (Option.some.inj count)
    have o := g.2 i _ hw j _ hr
    simpa [Group,entry,lookupGroup,orig,original] using o
end OrdinaryNames
