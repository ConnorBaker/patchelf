import Geometry
open Patchelf Elf ClassView MappedPathSet CLI
namespace StructuralSet
attribute [local instance] byteArrayLawfulBEq

/-- A complete no-cache AArch64 preflight returning the identical changed proposal
has checked the remaining relocation on these bytes as well. -/
theorem registered (src raw out : ByteArray) (dest file : String) (keep : Bool)
    (opts : Options) (wide : src[4]? = some 2) (little : src[5]? = some 1)
    (cpu : src[18]? = some 183) (mode : opts.forceRpath = false)
    (original : pathNameSource src = .ok (some s))
    (basis : PathOccurrences.evidence src raw false = .ok (.registered (some s)))
    (parseOK : parse src = .ok p) (cache : ResolutionCache.cacheOwner src p.elf = .ok none)
    (has : hasRequestRole s raw = true) (changed : out ≠ src)
    (success : pathOrNeededBytes (OrdinaryRun.args raw dest file keep) opts src out = .ok (out,warn)) :
    (PackageSet.observe raw).check src out = .ok () := by
  let a := OrdinaryRun.args raw dest file keep
  have cacheOut : cacheRemovalPublication src out (fun _ => .error "") false = .ok out := by
    simp [cacheRemovalPublication,cachePublication,wide,little];rfl
  have noHeaders : lowerExecHeaders src out (opts.pageSize.getD 4096) = none := by
    unfold lowerExecHeaders
    have g : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by simp [cpu,guard];rfl
    rw [g]; rfl
  have startup : retainStartupTable src out opts.pageSize = .ok out := by
    rw [retainStartupTable];simp [cpu];rfl
  have edits : a.editsSearchPath = true := by cases keep <;> rfl
  have plain : a.ordinaryPathSet = true := by cases keep <;> rfl
  have noRepl : a.replacements = [] := rfl
  have noRemove : a.has "--remove-rpath" = false := by cases keep <;> rfl
  have noNeed : a.bytesValue "--remove-needed" = none := rfl
  have noImports : ordinaryI386Imports a src = none := by simp [ordinaryI386Imports,ordinaryI386Set,wide]
  have okbind {α β : Type} (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl
  change pathOrNeededBytes a opts src out = _ at success
  simp [pathOrNeededBytes,pathBytes,cacheOut,edits,noRepl,plain,noHeaders,noRemove,noNeed,
    noImports,publishedMipsRoles,linuxMips32,wide,okbind,Id.run,bindOK] at success
  obtain ⟨⟨u,reloc⟩,_,ok⟩ := success
  cases u
  change (fun x => (x,_)) <$> flagBytes a opts src out = .ok (out,warn) at ok
  cases h : flagBytes a opts src out with
  | error e => simp [h,Functor.map,Except.map] at ok
  | ok bytes =>
    simp [h,Functor.map,Except.map] at ok
    have same := ok.1
    subst bytes
    obtain ⟨ds,demand,placed⟩ := geometry src out out raw dest file keep opts _ wide cpu (mode ▸ basis) has changed h
    exact (remaining src out raw out dest file keep opts wide mode original basis parseOK cache has
      changed changed demand placed startup h).trans reloc

end StructuralSet
