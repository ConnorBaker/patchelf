import ObjectPairs
open Patchelf.Elf ClassView StoredNeeded
open FixedOrigin.Version
namespace FixedOrigin.Objects

def pairs (src : ByteArray) (q : Output dst) (old new : View) (left right : List LoadPages) :
    (as bs : List ObjectLocation) → Except String (PLift
      (objectValues old src left as = objectValues new dst right bs))
  | [],[] => pure ⟨rfl⟩
  | a::as,b::bs => do
    let ⟨head⟩ ← pair src q old new left right a b
    let ⟨tail⟩ ← pairs src q old new left right as bs
    return ⟨by
      dsimp only [single] at head
      unfold objectValues at tail ⊢
      simp only [List.mapM_cons]
      rw [head,tail]⟩
  | _,_ => throw "different projected object cardinality"

def fileValues (src : ByteArray) (objects : List ObjectLocation) :=
  objects.map fun obj => (obj.table,obj.symbol,obj.file.map (·.bytes src))

def Output.files (q : Output dst) : (objects : List ObjectLocation) →
    Except String {values // fileValues dst objects = values}
  | [] => pure ⟨[],rfl⟩
  | obj::objects => do
    let file ← match h : obj.file with
      | none => pure (⟨none,by simp [h]⟩ : {b // obj.file.map (·.bytes dst) = b})
      | some area => do
        let ⟨fit⟩ ← ensure (area.pos+area.len ≤ q.size) "unbacked declared object file"
        let ⟨raw,read⟩ ← q.window area
        pure ⟨some raw,by simp [h,read]⟩
    let ⟨tail,rest⟩ ← Output.files q objects
    return ⟨(obj.table,obj.symbol,file.val)::tail,by
      simp only [fileValues] at rest ⊢
      simp only [List.map_cons,file.property,rest]⟩

def files (src : ByteArray) (q : Output dst) (as bs : List ObjectLocation) :
    Except String (PLift (fileValues src as = fileValues dst bs)) := do
  let ⟨vs,read⟩ ← Output.files q bs
  let ⟨same⟩ ← ensure (vs = fileValues src as) "changed declared object file identity or bytes"
  return ⟨(read.trans same).symm⟩

end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.pairs
