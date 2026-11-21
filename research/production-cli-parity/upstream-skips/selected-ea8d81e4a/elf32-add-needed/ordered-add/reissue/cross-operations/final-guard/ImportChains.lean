import ImportWorlds
open Patchelf Elf CLI ClassView PathVersionNeeds I386Image VersionSupport.PoolRecords
namespace ImportPlacement

def equalRead (a : Captured old) (b : Captured new) (va n : Nat) :
    Except String (PLift (b.x.v.runtimeBytes (some b.x.role.layers) new va n =
      a.x.v.runtimeBytes (some a.x.role.layers) old va n)) := do
  let ⟨x,hx⟩ ← a.read va n
  let ⟨y,hy⟩ ← b.read va n
  let ⟨same⟩ ← demand (y=x) "incompatible planned read at selected address"
  return ⟨hy.trans ((congrArg Except.ok same).trans hx.symm)⟩

def chains (a : Captured old) (b : Captured new) (text : ByteArray)
    (fmt : b.x.v.format=a.x.v.format) (size : old.size≤new.size) :
    Except String (PLift (PathVersionNeeds.role new b.x.v b.x.raw = PathVersionNeeds.role old a.x.v a.x.raw)) := do
  let r := a.x.raw
  let t := b.x.raw
  let k := 0x6ffffffe
  let va ← dynamicValue r.rows k "ambiguous version root" "missing version root"
  let ⟨ar⟩ ← demand (Root r va) "original version root"
  let ⟨br⟩ ← demand (Root t va) "planned version root"
  let left := image a.x.v old r va
  let right := image b.x.v new t va
  let ⟨es,hs⟩ ← getRead (MappedRequirements.readDemandChain a.x.v old r.layers ⟨r.pool⟩ va)
  let ⟨extended⟩ ← demand (t.pool=r.pool ∨ t.pool=((StringTable.mk r.pool).appendPathBytes text).bytes) "planned pool lacks original prefix"
  have ext : Extends left.pool right.pool := by
    intro i name h
    change (StringTable.mk t.pool).lookup i=some name
    rcases extended with same | extended
    · simpa only [same] using h
    · rw [extended]
      exact appends _ _ i name h
  let ⟨ok⟩ ← allIn (P := ValidEntry left right) es fun e _ => do
    let ⟨spans⟩ ← allIn (P := Backed left right) e.reads fun s _ => do
      let ⟨bound⟩ ← demand (va≤s.pos ∧ s.pos%4=0 ∧ s.pos+16≤256^b.x.v.format.word)
        "unsupported version record"
      let ⟨read⟩ ← equalRead a b s.pos 16
      have same : translate left right s.pos=s.pos := Nat.add_sub_of_le bound.1
      return ⟨bound.1,by simpa only [same] using bound.2.1,
        by simpa only [same] using bound.2.2,by simpa only [same] using read⟩
    return ⟨spans,(fun raw _ name h => ext _ name h),(fun _ _ raw _ name h => ext _ name h)⟩
  return ⟨role_ok left right r t rfl rfl ar br fmt size hs ok⟩

end ImportPlacement
