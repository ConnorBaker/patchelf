import World
open Patchelf Elf ClassView I386Image StoredNeeded
namespace Patchelf.Elf.ClassView.MappedPathSet.PoolSource

abbrev E := Except String
inductive Origin
  | linked (role : Nat)
  | runtime (world origin : Nat)
def Origin.initial (k : Origin) (source : PathNameSource) : Option PathNameRole := do
  match k with
  | .linked n => source.linked[n]?
  | .runtime i j => (← source.worlds[i]?).2[j]?

def links (v : View) := v.sections.zipIdx.filterMap fun (sec,i) =>
  if sec.kind==6 then some (i,sec.link) else none
def keys (ws : List World) := ws.map fun (page,_,origins) => (page,origins)
def roster (src : ByteArray) := do
  let v ← view src
  let ws ← phtWorlds v (fun n => v.format.field src v.format.program (v.phBase n)) .both
  return (links v,keys ws)

def Origin.read (k : Origin) (out : ByteArray) := match k with
  | .linked n => do
    let v ← view out
    let (i,_) ← (links v)[n]?.elim (.error "missing linked role") .ok
    linkedRead out i
  | .runtime i j => mappedRead out i j

structure Start (src raw : ByteArray) (force : Bool) where
  source : PathNameSource
  plan : Plan
  original : pathNameSource src = .ok (some source)
  selected : select src source raw force = .ok plan
  first : First src raw plan
  frame : (plan.model src source.view.format).Frame

  sameRoster : roster src=roster (image plan src)

def start (src raw : ByteArray) (force : Bool) : E (Start src raw force) := do
  let ⟨some s,original⟩ ← getRead (pathNameSource src) | throw "missing acquired roles"
  let ⟨p,selected⟩ ← getRead (select src s raw force)
  let ⟨license⟩ ← demand (Licensed src p.words p.reads) "conflicting original assignments"
  let ⟨payload⟩ ← demand (p.words.any (fun w => decide (w=(p.area,copied p raw)))=true) "missing copy assignment"
  let ⟨frame⟩ ← (p.model src s.view.format).enroll
  let m := p.model src s.view.format
  let ⟨before,orig⟩ ← getRead (roster src)
  let ⟨ws,hw⟩ ← getRead (phtWorlds m.v m.ph .both)
  let ⟨layout⟩ ← demand (before=(links m.v,keys ws)) "changed ordered role identities"
  have sameRoster : roster src=roster (image p src) := by
    rw [orig,layout,←show m.out=image p src from model_out,roster,m.parsed frame]
    dsimp only [bind,Except.bind]
    rw [(worlds frame).trans hw]; rfl
  return ⟨s,p,original,selected,⟨license,by obtain ⟨w,hw,he⟩ := List.any_eq_true.mp payload; exact of_decide_eq_true he ▸ hw⟩,frame,sameRoster⟩

def Start.observe (s : Start src raw force) (k : Origin) :
    E { xs : PathStrings // ∃ role, k.initial s.source=some role ∧
      k.read src=.ok xs ∧ pathRoleStrings role.pool role.rows=.ok xs ∧ k.read (image s.plan src)=.ok xs } := do
  let get (r : Option PathNameRole) : E { v // r=some v } := match r with
    | some v => .ok ⟨v,rfl⟩ | none => .error "missing original occurrence"
  let ⟨old,h⟩ ← get (k.initial s.source)
  let ⟨xs,seen⟩ ← getRead (pathRoleStrings old.pool old.rows)
  let ⟨before,original⟩ ← getRead (k.read src)
  let ⟨agree⟩ ← demand (before=xs) "original ordinal mismatch"
  have go : E (PLift (k.read (image s.plan src) = pathRoleStrings old.pool old.rows)) := by
    cases k with
    | linked n => exact do
      let m := s.plan.model src s.source.view.format
      let ⟨(i,_),hi⟩ ← getRead ((links m.v)[n]?.elim (.error "missing linked role") .ok)
      let ⟨read⟩ ← linked s.plan src raw s.source.view.format s.first s.frame i old
      return ⟨by
        rw [←show m.out=image s.plan src from model_out,Origin.read,m.parsed s.frame]
        dsimp only [bind,Except.bind]; rw [hi]; exact read⟩
    | runtime i j => exact runtime s.plan src raw s.source.view.format s.first s.frame i j old
  let ⟨eq⟩ ← go
  return ⟨xs,old,h,original.trans (congrArg Except.ok agree),seen,eq.trans seen⟩
abbrev Roster := Array (Nat × Nat) × List (Nat × List Nat)
def occurrences (r : Roster) : List Origin :=
  (List.range r.1.size).map .linked ++ r.2.zipIdx.flatMap fun ((_,os),i) =>
    (List.range os.length).map (.runtime i)

private def each (s : Start src raw force) (ks : List Origin) :
    E (PLift (∀ k ∈ ks, ∃ xs, k.read src=.ok xs ∧ k.read (image s.plan src)=.ok xs)) := do
  match ks with
  | [] => return ⟨by simp⟩
  | k::rest =>
    let ⟨xs,seen⟩ ← s.observe k
    let ⟨tail⟩ ← each s rest
    return ⟨by
      obtain ⟨_,_,a,_,b⟩ := seen
      intro k' h; rcases List.mem_cons.mp h with rfl|hr
      · exact ⟨xs,a,b⟩
      · exact tail _ hr⟩

def Start.all (s : Start src raw force) :
    E { r : Roster // roster src=.ok r ∧ roster (image s.plan src)=.ok r ∧
      ∀ k ∈ occurrences r, ∃ xs, k.read src=.ok xs ∧ k.read (image s.plan src)=.ok xs } := do
  let ⟨r,hr⟩ ← getRead (roster src)
  let ⟨all⟩ ← each s (occurrences r)
  return ⟨r,hr,s.sameRoster.symm.trans hr,all⟩
end Patchelf.Elf.ClassView.MappedPathSet.PoolSource
