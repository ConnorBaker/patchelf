import PathlessRoute
open Patchelf Elf ClassView StoredNeeded I386Image
namespace PoolAppend.Empty
set_option smartUnfolding false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
structure Source (src : ByteArray) where
  v : View
  seen : view src=.ok v
  narrow : v.format.wide=false
  dyn : ClassView.Section
  pool : ClassView.Section
  sd : v.section src ".dynamic"=.ok dyn
  sp : v.section src ".dynstr"=.ok pool
  idx : Nat
  unique : uniqueIndex v.sections (·==pool) "dynamic string pool"=.ok idx
  refs : Array (Nat × ByteArray)
  strings : v.dynamicStrings src=.ok refs
  absent : refs.any (fun (k,_) => k==15 || k==29)=false
  cache : (v.section src ".note.nixos.ldcache").isOk=false

def capture (src : ByteArray) : Except String (Source src) := do
  let ⟨v,hv⟩ ← getRead (view src)
  let ⟨n⟩ ← demand (v.format.wide=false) "requires ELF32"
  let ⟨d,hd⟩ ← getRead (v.section src ".dynamic")
  let ⟨p,hp⟩ ← getRead (v.section src ".dynstr")
  let ⟨i,hi⟩ ← getRead (uniqueIndex v.sections (·==p) "dynamic string pool")
  let ⟨r,hr⟩ ← getRead (v.dynamicStrings src)
  let ⟨a,c⟩ ← demand (r.any (fun (k,_) => k==15 || k==29)=false ∧
      (v.section src ".note.nixos.ldcache").isOk=false) "existing path or named cache"
  return ⟨v,hv,n,d,p,hd,hp,i,hi,r,hr,a,c⟩

private theorem okBind (a : α) (k : α → Except ε β) : ((Except.ok a : Except ε α) >>= k) = k a := rfl

attribute [local irreducible] uniqueIndex View.dynamicStrings View.section view
theorem identity (h : Source src) (force : Bool) (page : Nat) :
    setClassPath src ByteArray.empty force none page false=.ok src := by
  rw [set_pathless h.seen h.narrow h.strings h.absent]
  unfold insertDynamicString
  rw [h.seen,okBind,h.sd,okBind,h.sp,okBind,h.unique,okBind,h.strings,okBind]
  rw [h.absent,h.cache]
  cases force <;> rfl
end PoolAppend.Empty
#print axioms PoolAppend.Empty.identity
