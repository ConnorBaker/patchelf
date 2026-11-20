import OriginalPublish
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance DecidableEq for Format, RelocationTable, PathNameMeaning, VersionReference.Request, VersionReference.Binding, PathVersionNeeds.Import
open OriginalComparison.ForceCLI MappedPathSet Patchelf.Research.FreshPath
private def caseRead (x : Except String α) : Except String {v // x=.ok v} := match x with
  | .ok a => .ok ⟨a,rfl⟩ | .error e => .error e

/-- Finite comparison against the erased member of the pair. It is deliberately
separate from the source-only acquisition to be provided by the role-frame proof. -/
def demonstrator (src text : ByteArray) (file dest : String) : Except String
    {out : ByteArray // ∀ debug w w', IO.FS.readBinFile ⟨file⟩ w=.ok src w' →
      flagFile (OriginalComparison.ForceCLI.args text dest #[file])
       (OriginalComparison.ForceCLI.singleOptions dest debug) ⟨file⟩ w =
        (do output ⟨dest⟩ out; warning src out) w'} := do
  let some ⟨pe,q⟩ := fullOutput src text dest #[file] | throw "missing cache output"
  let ⟨some s,seen⟩ ← caseRead (pathNameSource src) | throw "missing original path roles"
  let ⟨ready⟩ ← occurrenceReady s text
  let f ← q.fit
  let t := f.val
  let clean := emit src q.b.x.val
  let ⟨d,old⟩ ← caseRead (PathVersionNeeds.atSource src s)
  let ⟨d',freshDemand⟩ ← caseRead (PathVersionNeeds.atSource clean t)
  let ⟨imp0,read0⟩ ← caseRead (PathVersionNeeds.importsAt src s d)
  let ⟨imp1,read1⟩ ← caseRead (PathVersionNeeds.importsAt clean t d)
  let ⟨r0,rel0⟩ ← caseRead (relocationViews src View.i386ProgramRoles DirectRelocations.sample)
  let ⟨r1,rel1⟩ ← caseRead (relocationViews clean View.i386ProgramRoles DirectRelocations.sample)
  let ⟨x,initial⟩ ← caseRead (initialObjectsAt src s)
  let objs ← CacheObject.sourcePlan src q.b.x.val q.b.valid q.b.n s t
  let ob := objs.result t rfl rfl rfl
  let some ⟨rt,live⟩ := q.b.rt.attach | throw "runtime cache absent"
  if h : hasRequestRole s text=true ∧
    src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183 ∧ (OS.qualify q).isSome=true ∧
    s.meaning=t.meaning ∧ policies s=policies t ∧ (d' == d)=true ∧ (imp0 == imp1)=true ∧ r0=r1 then
    return ⟨_,by
      obtain ⟨has,cls,le,arch,os,meaning,policy,after,imp,rel⟩ := h
      have after := eq_of_beq after
      have imp := eq_of_beq imp
      let p : PreEdit src clean s t q.b.n := ⟨meaning,policy,d,old,after ▸ freshDemand,read0.trans ((congrArg Except.ok imp).trans read1.symm),rel0.trans ((congrArg Except.ok rel).trans rel1.symm),x,initial,by simpa only [initial,Except.map] using ob⟩
      exact q.publish s t q.parseOriginal live seen ready has ⟨cls,le,arch⟩ os f rfl p⟩
  throw "paired observations differ"
