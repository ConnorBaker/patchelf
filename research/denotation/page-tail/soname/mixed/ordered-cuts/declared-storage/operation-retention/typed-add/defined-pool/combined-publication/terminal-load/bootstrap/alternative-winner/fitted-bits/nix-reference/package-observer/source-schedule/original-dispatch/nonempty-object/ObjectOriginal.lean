import ObjectFrames
open Patchelf Elf ClassView StoredNeeded MappedPathSet VersionSupport
namespace NonemptyObjects

def Files (src : ByteArray) (ws : Words) (os : List ObjectLocation) :=
  ∀ o ∈ os, ∀ a, o.file = some a → physical src ws a

def Memory (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (os : List ObjectLocation) :=
  ∀ o ∈ os, PayloadFrame src ws v ls o.memory

private theorem fileData (fs : Files src ws os) (ho : o ∈ os) :
    o.file.map (·.bytes (emit src ws))=o.file.map (·.bytes src) := by
  cases h : o.file with
  | none => rfl
  | some a => exact congrArg some (emit_read (fs o ho a h) (by simp))

private theorem values (p : Nat) (fs : Files src ws os) (mem : Memory src ws v ls os) :
    objectValues v (emit src ws) ls os p=objectValues v src ls os p := by
  apply mapM_keys os os id _ _ rfl
  intro o ho x _ eq
  change x=o at eq; subst x
  simp only [fileData fs ho,NonemptyObjects.objectPayload_eq p (mem o ho)]

structure Role (src : ByteArray) (ws : Words) (s : PathNameSource) (os : List ObjectLocation) (r : PathNameRole) : Prop where
  declared : Memory src ws s.view r.layers os
  symbols : ∀ addr, dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols"=.ok addr →
    VirtualFrame src ws s.view r.layers addr ((r.symbols.foldl (fun n ns => max n ns.size) 0)*s.view.format.symbol.size)
  runtime : ∀ actual, runtimeObjects src s r=.ok actual → Files src ws actual ∧ Memory src ws s.view r.layers actual

private def observation (b : ByteArray) (s : PathNameSource) (p : Nat) (os : List ObjectLocation) (r : PathNameRole) := do
  let declared ← objectValues s.view b r.layers os p
  let actual ← runtimeObjectValues b s r p
  return (declared,actual)

private theorem roleEq (p : Nat) (s t : PathNameSource) (r q : PathNameRole) (view : t.view=s.view)
    (key : objectKey q=objectKey r) (fs : Files src ws os) (fr : Role src ws s os r) :
    observation (emit src ws) t p os q=observation src s p os r := by
  have layers : q.layers=r.layers := congrArg (fun k => k.2.1) key
  simp only [observation,runtimeObjectValues,runtimeObjects_eq src ws s t r q view key fr.symbols,view,layers,values p fs fr.declared]
  cases old : runtimeObjects src s r with
  | error => rfl
  | ok actual =>
    obtain ⟨files,mem⟩ := fr.runtime actual old
    simp only [bind,Except.bind,values p files mem]

theorem initialEq (s t : PathNameSource) (view : t.view = s.view)
    (links : t.linked.map (·.extent) = s.linked.map (·.extent)) (worlds : objectWorldKeys t=objectWorldKeys s)
    (metadata : Metadata src ws s) (os : List ObjectLocation) (read : pathObjects src s=.ok os)
    (fs : Files src ws os) (rs : ∀ w ∈ s.worlds, ∀ r ∈ w.2, Role src ws s os r) :
    initialObjectsAt (emit src ws) t=initialObjectsAt src s := by
  obtain ⟨locations,structured⟩ := objectLocations s t view links worlds metadata
  have bytes : os.map (fun o => (o.table,o.symbol,o.file.map (·.bytes (emit src ws)))) =
      os.map (fun o => (o.table,o.symbol,o.file.map (·.bytes src))) := by
    apply List.map_congr_left
    intro o ho;exact congrArg (fun k => (o.table,o.symbol,k)) (fileData fs ho)
  have all : t.worlds.mapM (fun (p,rs) => do return (p, ← rs.mapM (observation (emit src ws) t p os))) =
      s.worlds.mapM (fun (p,rs) => do return (p, ← rs.mapM (observation src s p os))) := by
    apply mapM_keys s.worlds t.worlds (fun (p : Nat × List PathNameRole) => (p.1,p.2.map objectKey)) _ _ worlds
    rintro ⟨p,old⟩ hw ⟨q,new⟩ _ h
    obtain ⟨pages,ks⟩ := Prod.mk.inj h
    change q=p at pages
    subst q
    exact congrArg (fun x : Except String _ => do return (p, ← x))
      (mapM_keys old new objectKey _ _ ks (fun a ha b _ key => roleEq p s t a b view key fs (rs _ hw a ha)))
  unfold observation at all
  simp only [bind,Except.bind] at all
  simp only [initialObjectsAt,locations,read,emit_size,structured,bytes,bind,Except.bind,all]
