import Runtime

namespace RetagPackage
open Patchelf.Elf ClassView StoredNeeded StoredRunpath

private def check (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

/-- Acquire the actual PT and linked owners from the original file. The two
    pools may have independent file backing if they decode the same names. -/
def acquire (src : ByteArray) (words : α → Words)
    (choose : Header → List Row → Except String (α × List Row × List Span)) :
    Except String ((a : α) × (refs : Array (Nat × ByteArray)) × Rights src (words a) refs) := do
  let ⟨((v,p,s),trace),root⟩ ← marked ((tables src.size).run src)
  let ⟨i,chosen⟩ ← marked (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let ⟨t,back⟩ ← marked (v.backingWith src.size p (p i .address) (p i .fileSize))
  let ⟨origin⟩ ← check ((t.pos == p i .offset) = true) "runtime origin"
  let ⟨fits⟩ ← check (t.within src.size = true) "runtime extent"
  let ⟨di,diOK⟩ ← marked (uniqueIndex v.sections (·.kind == 6) "linked DYNAMIC")
  let ⟨present⟩ ← check (v.sections[di]?.isSome = true) "missing linked DYNAMIC"
  let dyn := v.sections[di]?.get present
  have dyOK : v.sections[di]? = some dyn := (Option.some_get present).symm
  let ⟨presentLink⟩ ← check (v.sections[dyn.link]?.isSome = true) "missing linked pool"
  let linked := v.sections[dyn.link]?.get presentLink
  have linkOK : v.sections[dyn.link]? = some linked := (Option.some_get presentLink).symm
  let ⟨kind⟩ ← check ((linked.kind == 3) = true) "invalid linked STRTAB"
  let ⟨sectionFits⟩ ← check (dyn.file.within src.size = true) "invalid linked extent"
  let ⟨same⟩ ← check (t.pos = dyn.file.pos) "different PT/SHT origins"
  let h : Header := ⟨v,p,s,dyn,linked,t⟩
  let rs ← PrintPath.runtimeRows src v.format t
  let (a,wanted,extra) ← choose h rs
  let ⟨pool,coords⟩ ← marked (RuntimePathStop.pool h src.size wanted)
  let ⟨refs,names⟩ ← marked (refStrings (pool.bytes src) wanted.toArray)
  let ⟨linkedRefs,ln⟩ ← marked (refStrings (linked.file.bytes src) wanted.toArray)
  let ⟨equal⟩ ← check (linkedRefs = refs) "linked and runtime names differ"
  have sectionNames := ln.trans (congrArg Except.ok equal)
  let frame := pool :: linked.file :: (extra ++ trace)
  let ⟨license⟩ ← check (Licensed src (words a) frame) "tag conflicts with header or pool"
  let some pref := prefix? src (words a) frame h wanted | throw "prefix not licensed"
  return ⟨a,refs,⟨h,trace,frame,i,wanted,pool,root,chosen,back,origin,same,fits,
    di,diOK,dyOK,linkOK,kind,sectionFits,(by simp [frame,h]),sectionNames,
    (fun a mem => by simp [frame,mem]),(by simp [frame]),license,pref.down,coords,names⟩⟩

def source (src : ByteArray) (pos : Nat) :
    Except String ((refs : Array (Nat × ByteArray)) × Rights src (writes pos) refs) := do
  let ⟨(),refs,r⟩ ← acquire src (fun _ : Unit => writes pos) fun h rs => do
    let some (old,k) := rs.zipIdx.findRev? (·.1.1 == 29) | throw "missing RUNPATH"
    let _ ← check ((h.field k .tag).pos = pos ∧ (h.field k .tag).len = 8) "different runtime retag ordinal"
    let wanted := rs.set k (15,old.2)
    return ((),wanted,[⟨0,pos⟩,⟨pos+8,src.size-(pos+8)⟩])
  return ⟨refs,r⟩

end RetagPackage
