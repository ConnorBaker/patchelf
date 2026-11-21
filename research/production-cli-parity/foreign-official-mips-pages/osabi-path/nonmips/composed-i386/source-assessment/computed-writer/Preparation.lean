import ComputedStage
import GeometrySource
open Patchelf Elf ClassView StoredNeeded I386Image
namespace PoolAppend

def Source.base (o : Source src text) (i : Nat) := o.dyn.file.pos+i*o.v.format.dynamic.size
def Source.ids (o : Source src text) :=
  (Array.range (o.dyn.file.len/o.v.format.dynamic.size)).takeWhile
    (fun i => o.v.format.field src o.v.format.dynamic (o.base i) .tag != 0)
def Source.virtualEnd (o : Source src text) :=
  let p := o.v.format.field src o.v.format.program (o.v.phBase o.load)
  p .address+p .fileSize

def Source.Profile (o : Source src text) (refs : Array (Nat × ByteArray)) (di tag : Nat) : Prop :=
  o.v.format.wide=false ∧ o.v.format.msb=false ∧
  o.v.format.field src o.v.format.header 0 .machine=3 ∧
  text.isEmpty=false ∧ (tag=15 ∨ tag=29) ∧
  refs.any (fun (key,_) => key==15 || key==29)=false ∧
  (o.v.section src ".note.nixos.ldcache").isOk=false ∧
  o.ds=o.dyn.link ∧ o.pool.kind=3 ∧ o.dyn.kind=6 ∧ o.ds≠o.v.names ∧
  0<o.pool.file.len ∧ src[o.pool.file.pos+o.pool.file.len-1]?=some 0 ∧
  (let p := o.v.format.field src o.v.format.program (o.v.phBase di)
   p .offset=o.dyn.file.pos ∧ p .address=o.dyn.addr ∧ p .fileSize=o.dyn.file.len) ∧
  (let p := o.v.format.field src o.v.format.program (o.v.phBase o.load)
   p .fileSize=p .memorySize ∧ p .flags &&& 6=4) ∧
  o.v.ehdr.pos+o.v.ehdr.len≤o.cut ∧ o.v.pht.pos+o.v.pht.len≤o.cut ∧
  o.move.addr % max 1 (o.v.format.field src o.v.format.sectionTable (o.v.shBase o.ds) .alignment)=0 ∧
  o.virtualEnd+o.area.len≤256^o.v.format.word
instance : Decidable (Source.Profile o refs di tag) := by unfold Source.Profile; infer_instance

structure Prepared (o : Source src text) (tag page : Nat) where
  refs : Array (Nat × ByteArray)
  di : Nat
  tab : Nat
  sizeRow : Nat
  reference : o.v.dynamicStrings src=.ok refs
  runtime : runtimeStrings o.v src=.ok refs
  program : uniqueIndex o.v.segments (·.kind==2) "runtime DYNAMIC"=.ok di
  profile : o.Profile refs di tag
  spare : o.v.format.checkSpare src o.dyn.file o.ids.size=.ok ()
  strtab : uniqueIndex o.ids (fun i => o.v.format.field src o.v.format.dynamic (o.base i) .tag==5) "DT_STRTAB"=.ok tab
  strsz : uniqueIndex o.ids (fun i => o.v.format.field src o.v.format.dynamic (o.base i) .tag==10) "DT_STRSZ"=.ok sizeRow
  extents : o.v.format.field src o.v.format.dynamic (o.base tab) .value=o.pool.addr ∧
    o.v.format.field src o.v.format.dynamic (o.base sizeRow) .value=o.pool.file.len
  tail : checkTailPages o.v src o.load (max 1 page) ⟨o.virtualEnd,o.area.len⟩ o.virtualEnd o.area.len=.ok ()
  stage : Stage o page tab sizeRow o.ids.size tag

/-- Source selection and the actual original-only checks of the no-interpreter,
    absent-path growth route. Candidate/final readers are never executed here. -/
def Source.prepare (o : Source src text) (tag page : Nat) : Except String (Prepared o tag page) := do
  let ⟨refs,hr⟩ ← getRead (o.v.dynamicStrings src)
  let ⟨rt,htr⟩ ← getRead (runtimeStrings o.v src)
  let ⟨same⟩ ← demand (rt=refs) "source runtime string meanings differ"
  let ⟨di,hdi⟩ ← getRead (uniqueIndex o.v.segments (·.kind==2) "runtime DYNAMIC")
  let ⟨profile⟩ ← demand (o.Profile refs di tag) "unsupported original i386 pathless layout"
  let ⟨u,spare⟩ ← getRead (o.v.format.checkSpare src o.dyn.file o.ids.size)
  let ⟨a,ha⟩ ← getRead (uniqueIndex o.ids (fun i => o.v.format.field src o.v.format.dynamic (o.base i) .tag==5) "DT_STRTAB")
  let ⟨b,hb⟩ ← getRead (uniqueIndex o.ids (fun i => o.v.format.field src o.v.format.dynamic (o.base i) .tag==10) "DT_STRSZ")
  let ⟨extents⟩ ← demand (o.v.format.field src o.v.format.dynamic (o.base a) .value=o.pool.addr ∧
    o.v.format.field src o.v.format.dynamic (o.base b) .value=o.pool.file.len) "dynamic string extent disagrees with section"
  let ⟨t,tail⟩ ← getRead (checkTailPages o.v src o.load (max 1 page) ⟨o.virtualEnd,o.area.len⟩ o.virtualEnd o.area.len)
  let stage ← o.computedStage page a b o.ids.size tag
  return ⟨refs,di,a,b,hr,by simpa only [same] using htr,hdi,profile,
    by cases u; exact spare,ha,hb,extents,by cases t; exact tail,stage⟩
end PoolAppend
#print axioms PoolAppend.Source.prepare
