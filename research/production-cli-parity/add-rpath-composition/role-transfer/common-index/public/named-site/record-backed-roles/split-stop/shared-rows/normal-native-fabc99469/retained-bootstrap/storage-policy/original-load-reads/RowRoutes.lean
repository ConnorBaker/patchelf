import Elect
open Patchelf Elf ClassView StoredNeeded PoolAppend
namespace EarlierRoot

abbrev Row := Slot → Nat
abbrev Pages := [4096,8192,16384,32768,65536]
def ordinaryLoads (rows : List Row) := rows.filter fun r => r .kind==1
def nonemptyLoads (rs : List Row) := rs.filter fun r => r .fileSize != 0 || r .memorySize != 0
def mainCell (pht : Span) (r : Row) := if r .offset ≤ pht.pos && pht.pos < r .offset+r .fileSize
  then some (r .address+(pht.pos-r .offset)) else none
def phdrCell (r : Row) := if r .kind==6 then some (r .address) else none
def con (g : Nat) (r : Row) := r .address%g==r .offset%g

-- Each list is in PHT order. The first two select PHT addressing, then eligibility and each ordered layer.
structure Contributions (pht : Span) (rs qs : List Row) : Prop where
  main : (ordinaryLoads rs).map (mainCell pht) = (ordinaryLoads qs).map (mainCell pht)
  phdr : rs.map phdrCell = qs.map phdrCell
  common : ∀ g ∈ Pages, (ordinaryLoads rs).map (con g) = (ordinaryLoads qs).map (con g)
  linux : ∀ g ∈ Pages, ((nonemptyLoads (ordinaryLoads rs)).map (activePages false g)) =
    ((nonemptyLoads (ordinaryLoads qs)).map (activePages false g))
  glibc : ∀ g ∈ Pages, (ordinaryLoads rs).map (activePages true g) = (ordinaryLoads qs).map (activePages true g)

private theorem lastCell (f : α → Option β) (h : a.map f=b.map f) :
    List.findSomeRev? f a=List.findSomeRev? f b := by
  have form (xs : List α) : xs.findSomeRev? f=(xs.map f).findSomeRev? id := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.findSomeRev?,List.map_cons,ih,id]
  rw [form a,form b,h]

private theorem routed (v q : View) (a b : Nat → Row) (span : v.pht=q.pht)
    (h : Contributions v.pht ((List.range v.segments.size).map a) ((List.range q.segments.size).map b))
    (opened : Bool) :
    phtWorlds v a (if opened then .glibcOpened else .linuxMain) (activePages opened) true =
    phtWorlds q b (if opened then .glibcOpened else .linuxMain) (activePages opened) true := by
  let p := v.pht
  let rs := (List.range v.segments.size).map a
  let qs := (List.range q.segments.size).map b
  have m : mainPhtAddress p (ordinaryLoads rs)=mainPhtAddress p (ordinaryLoads qs) :=
    congrArg (·.getD 0) (lastCell _ h.main)
  have e := lastCell _ h.phdr
  have gl (ls : List LoadPages) : glibcPhtAddress p rs ls=glibcPhtAddress p qs ls := by
    have ee : rs.findSomeRev? (fun p => if p .kind==6 then some (p .address) else none) =
        qs.findSomeRev? (fun p => if p .kind==6 then some (p .address) else none) := e
    simp only [glibcPhtAddress,ee]
  have congruent (g) (hg : g∈Pages) :
      (ordinaryLoads rs).all (con g)=(ordinaryLoads qs).all (con g) := by
    simpa only [List.all_map,Function.id_comp] using congrArg (List.all · id) (h.common g hg)
  have loop {α β : Type} {xs : List α} {init : β} {f g : α → β → Except String (ForInStep β)}
      (x : ∀ i∈xs, ∀ acc,f i acc=g i acc) : forIn xs init f=forIn xs init g :=
    List.forIn'_congr rfl rfl (fun i hi acc => x i hi acc)
  cases opened <;> unfold phtWorlds <;> simp only [Bool.false_eq_true,↓reduceIte,←span]
  all_goals
    congr 1
    apply loop
    intro g hg acc
    have c := congruent g hg
    have l := h.linux g hg
    have o := h.glibc g hg
    dsimp only [rs,qs,p,ordinaryLoads,nonemptyLoads,con] at c l o m gl
    have co : con g = (fun r => r .address%g==r .offset%g) := rfl
    rw [co] at c
    first | rw [c,l,m] | rw [c,o,gl]

def indexed (v : View) (p : Nat → Row) :=
  ((List.range v.segments.size).filter (fun i => p i .kind==1)).map (fun i => (i,p i .flags))
theorem sameRouting (v q : View) (a b : Nat → Row) (span : v.pht=q.pht) (flags : indexed v a=indexed q b)
    (h : Contributions v.pht ((List.range v.segments.size).map a) ((List.range q.segments.size).map b)) :
    routingFields v a=routingFields q b := by
  have main := routed v q a b span h false
  have opened := routed v q a b span h true
  change (do let w ← activeWorlds v a .both; pure (indexed v a,_)) = (do let w ← activeWorlds q b .both; pure (indexed q b,_))
  change phtWorlds v a .linuxMain (activePages false) true=phtWorlds q b .linuxMain (activePages false) true at main
  change phtWorlds v a .glibcOpened (activePages true) true=phtWorlds q b .glibcOpened (activePages true) true at opened
  dsimp only [activeWorlds]
  rw [flags,main,opened]
end EarlierRoot
