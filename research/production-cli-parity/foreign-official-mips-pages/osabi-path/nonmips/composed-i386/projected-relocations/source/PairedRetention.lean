import ProjectedDynamic
import ElectedRecords
open Patchelf Elf ClassView StoredNeeded I386Insertion DirectRelocations
open I386Relocations
namespace I386Image

private theorem ok_of_some (r : Except ε α) (v : α) (h : r.toOption=some v) : r=.ok v := by
  cases r with
  | error _ => contradiction
  | ok x => exact congrArg Except.ok (Option.some.inj h)

private def select (p : Pair) (rows : Rows) : Except String (PLift (p.Selected rows)) := do
  let ⟨all⟩ ← demand (∀ k : Fin p.coordinates.length,
    (coord rows p.coordinates[k].1).toOption=some p.coordinates[k].2) "projected relocation coordinate"
  return ⟨by
    intro k hk
    obtain ⟨j,bound,eq⟩ := List.getElem_of_mem hk
    subst k
    have applyAt := all ⟨j,bound⟩
    exact ok_of_some _ _ applyAt⟩

private theorem fromReads (src dst : ByteArray) (sf tf : Format)
    (old newRoles : List (Array (RelocationTable × Bool)))
    (read : relocationViews src View.i386ProgramRoles sample=.ok (sf,old))
    (target : relocationViews dst View.i386ProgramRoles sample=.ok (tf,newRoles))
    (same : (sf==tf && old.map (·.map Prod.fst)==newRoles.map (·.map Prod.fst))=true ∧
      ((old.zip newRoles).all fun (xs,ys) => (xs.zip ys).all fun (s,t) => !s.2 || t.2)=true) :
    retainRuntimeRelocations src dst=.ok () := by
  unfold retainRuntimeRelocations
  by_cases id : (src==dst)=true
  · simp [id,pure,Except.pure]
  simp only [if_neg id,pure_bind]
  unfold sample at read target
  simp only [read,target,bind,Except.bind]
  simp [same.1,need,pure,Except.pure]
  simpa using same.2

private theorem tables (v : View) (bs : ByteArray) (ls : List LoadPages) (o : Nat) (ext : Span)
    (rows : Rows) (pair : Pair) (nr np : Nat)
    (viewRead : view bs=.ok v) (pageRead : v.i386Pages bs=some ls)
    (roles : v.i386ProgramRoles bs ls=.ok [o,o]) (decl : v.dynamicExtents bs o=#[ext])
    (active : v.activeRuntimeRows bs ext.pos ext.len (some ls)=.ok rows)
    (coords : pair.Selected rows)
    (a : v.runtimeBytes (some ls) bs pair.rel nr=.ok pair.plain)
    (b : v.runtimeBytes (some ls) bs pair.plt np=.ok pair.jumps)
    (facts : pair.plain.size=nr ∧ pair.jumps.size=np ∧ ext.len≠0 ∧ v.format.word=4 ∧
      pair.plain.size≠0 ∧ pair.plain.size%8=0 ∧ pair.jumps.size≠0 ∧ pair.jumps.size%8=0 ∧
      relativeOffsets v.format 17 pair.plain=#[] ∧ relativeOffsets v.format 17 pair.jumps=#[]) :
    relocationViews bs View.i386ProgramRoles sample=.ok (v.format,[pair.sampled,pair.sampled]) := by
  obtain ⟨sa,sb,pos,word,na,ma,nb,mb,ar,br⟩ := facts
  exact pair.reopen v bs ls o viewRead pageRead roles ext rows decl pos active
    (pair.tables v bs ls rows coords word (sa.symm ▸ a) (sb.symm ▸ b) ⟨na,ma,nb,mb⟩ ar br)

def Model.relocations (p : Model) (g : p.Frame) (w : Geometry p) (rows : Rows)
    (active : p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)=.ok rows) :
    Except String (PLift (retainRuntimeRelocations p.src p.out=.ok ())) := do
  let rel ← required rows 17
  let plt ← required rows 23
  let nr ← required rows 18
  let np ← required rows 2
  let ⟨a,ha⟩ ← p.mappedBytes g w rel nr
  let ⟨b,hb⟩ ← p.mappedBytes g w plt np
  let pair : Pair := ⟨rel,plt,a,b⟩
  let ⟨coords⟩ ← select pair rows
  let ⟨facts⟩ ← demand (a.size=nr ∧ b.size=np ∧ w.ext.len≠0 ∧ p.format.word=4 ∧
      a.size≠0 ∧ a.size%8=0 ∧ b.size≠0 ∧ b.size%8=0 ∧
      relativeOffsets p.format 17 a=#[] ∧ relativeOffsets p.format 17 b=#[])
      "requires two nonempty complete i386 REL tables without implicit relative sites"
  have target := tables p.v p.out w.pages w.origin w.ext rows pair nr np
    w.parsed w.mapped w.selected w.declared active coords ha hb facts
  let ⟨(sf,old),read⟩ ← getRead (relocationViews p.src View.i386ProgramRoles sample)
  let newRoles := [pair.sampled,pair.sampled]
  let ⟨same⟩ ← demand ((sf==p.format && old.map (·.map Prod.fst)==newRoles.map (·.map Prod.fst))=true ∧
    ((old.zip newRoles).all fun (xs,ys) => (xs.zip ys).all fun (s,t) => !s.2 || t.2)=true)
    "source-projected record or alignment conflicts with original reader"
  return ⟨fromReads p.src p.out sf p.format old newRoles read target same⟩

end I386Image
#print axioms I386Image.Model.relocations
