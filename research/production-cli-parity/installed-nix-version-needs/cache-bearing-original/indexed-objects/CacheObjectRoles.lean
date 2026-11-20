import CacheObjectAcquire
open Patchelf.Elf ClassView StoredNeeded MappedPathSet VersionSupport
namespace CacheObject
abbrev PairValues := List ObjectValue × List ObjectValue
def shiftPair (n : Nat) (pair : PairValues) : PairValues := (pair.1.map (relocatedValue n),pair.2)
def values (src : ByteArray) (s : PathNameSource) (os : List ObjectLocation) (r : PathNameRole) :
    Except String PairValues := do
  return (← objectValues s.view src r.layers os, ←runtimeObjectValues src s r)

private theorem sameValues (os : List ObjectLocation)
    (files : ∀ o ∈ os, ∀ a, o.file = some a → physical src ws a)
    (memory : ∀ o ∈ os, Payload src ws v u ol nl o.memory) :
    objectValues u (emit src ws) nl os = objectValues v src ol os := by
  unfold objectValues
  apply mappedEq
  intro o ho
  have file : o.file.map (·.bytes (emit src ws)) = o.file.map (·.bytes src) := by
    cases h : o.file with
    | none => rfl
    | some a => exact congrArg some (emit_read (files _ ho a h) (by simp))
  simp only [file,payload_eq (memory o ho)]

def count (r : PathNameRole) := r.symbols.foldl (fun n names => max n names.size) 0
def symbolVA (r : PathNameRole) := dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols"

structure RolePlan (src : ByteArray) (ws : Words) (s : PathNameSource) (v : View)
    (os : List ObjectLocation) (r q : PathNameRole) where
  addr : Nat
  found : symbolVA r = .ok addr
  sym : FileOrigin src ws s.view v r.layers q.layers addr (count r*s.view.format.symbol.size)
  countEq : count q = count r
  vaEq : symbolVA q = .ok addr
  declared : ∀ o ∈ os, Payload src ws s.view v r.layers q.layers o.memory
  actual : List ObjectLocation
  read : runtimeObjects src s r = .ok actual
  files : ∀ o ∈ actual, ∀ a, o.file = some a → physical src ws a
  memory : ∀ o ∈ actual, Payload src ws s.view v r.layers q.layers o.memory

theorem RolePlan.compare (h : RolePlan src ws s t.view os r q) (format : t.view.format = s.view.format)
    (key : objectKey next = objectKey q) (n : Nat)
    (files : ∀ o ∈ os, ∀ a, o.file = some a → physical src ws a) :
    values (emit src ws) t (os.map (relocate n)) next = (values src s os r).map (shiftPair n) := by
  have layers : next.layers = q.layers := congrArg (fun k => k.2.1) key
  have c : count next = count r := (congrArg (fun k => k.2.2.1) key).trans h.countEq
  have va : symbolVA next = .ok h.addr := (congrArg (fun k => k.2.2.2) key).trans h.vaEq
  have runtime : runtimeObjects (emit src ws) t next = runtimeObjects src s r := by
    have hr := h.found
    have mem := h.sym.read
    dsimp only [count,symbolVA] at c va hr mem
    simp only [runtimeObjects,c,va,hr,format,layers]
    split
    · rfl
    · simp only [bind,Except.bind,mem]
  have declared := values_eq os n files h.declared
  have actual := sameValues h.actual h.files h.memory
  simp only [values,runtimeObjectValues,runtime,h.read,bind,Except.bind,layers,declared,actual]
  cases objectValues s.view src r.layers os <;> cases objectValues s.view src r.layers h.actual <;> rfl

def rolePlan (src : ByteArray) (ws : Words) (s : PathNameSource) (v : View)
    (os : List ObjectLocation) (r q : PathNameRole)
    (one : (a : Span) → Except String (PLift (physical src ws a))) : Except String (RolePlan src ws s v os r q) := do
  let ⟨addr,found⟩ ← marked (symbolVA r)
  let ⟨newVA,seen⟩ ← marked (symbolVA q)
  if h : count q = count r ∧ newVA = addr then
    let sym ← fileOrigin src ws s.view v r.layers q.layers addr (count r*s.view.format.symbol.size) one
    let ⟨declared⟩ ← allFacts (fun o : ObjectLocation => payload src ws s.view v r.layers q.layers o.memory one) os
    let ⟨actual,read⟩ ← marked (runtimeObjects src s r)
    let ⟨files⟩ ← objectFileSource src ws actual one
    let ⟨memory⟩ ← allFacts (fun o : ObjectLocation => payload src ws s.view v r.layers q.layers o.memory one) actual
    return ⟨addr,found,sym,h.1,seen.trans (congrArg Except.ok h.2),declared,actual,read,files,memory⟩
  else throw "projected runtime object symbol count or address differs"
end CacheObject
