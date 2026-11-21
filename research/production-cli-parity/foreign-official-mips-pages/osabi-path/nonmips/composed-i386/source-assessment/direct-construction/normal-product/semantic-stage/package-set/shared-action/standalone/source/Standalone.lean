import Patchelf.Elf.PathRoleRequest
import GroupedConstruction
import StandaloneArgs
import StandalonePublish
open Patchelf Elf ClassView StoredNeeded CLI I386Image I386Construction GroupDispatch ClassLiteral
namespace OrdinaryI386
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def Action (src out : ByteArray) (text dest file : String) (force : Bool) : Prop :=
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ dbg, flagFile (pathArgs text.toUTF8 dest force #[file]) (opts dest force dbg) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next dbg)) ∧
    _root_.main (argv text dest file force) = runOne file (fun dbg bytes =>
      if bytes = src then output dest src out else next dbg bytes)

private theorem okIO (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl
private theorem pureIO (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl

set_option maxHeartbeats 1200000 in
private theorem phase (m : OriginalMeaning src raw force src[7]! out)
    (profile : m.before.linuxI386 src=true) (dest file : String) (dbg : Bool)
    (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w=.ok src w') :
    flagFile (pathArgs raw dest force #[file]) (opts dest force dbg) ⟨file⟩ w =
      output dest src out w' := by
  let a := pathArgs raw dest force #[file]
  have adm : a.ordinaryPathSet=true := by cases force <;> rfl
  have scope : ordinaryI386Set a src=true := by simp [ordinaryI386Set, adm,m.elf32,m.seen,Except.toOption,profile]
  have prints : a.has "--print-rpath"=false := by cases force <;> rfl
  have abi : a.value "--set-os-abi"=none := by cases force <;> rfl
  have value : a.pathValue "--set-rpath"=some raw := by cases force <;> rfl
  have keep : a.has "--no-clobber-old-sections"=false := by cases force <;> rfl
  have original : src = m.staged := by simpa only [setClassOsAbi,beq_self_eq_true,if_true,pure,Except.pure,Except.ok.injEq] using m.header
  have edit' : directWithRoom src raw (if force then 15 else 29) 4096=.ok out := original.symm ▸ m.choice
  obtain ⟨vals,before,_⟩ := m.meaning.importValues
  have imports : checkI386Imports vals out=.ok () := by
    have all := m.meaning.imports
    simpa only [ImportPlacement.Guard,before,bind,Except.bind,checkI386Imports] using all
  have role : RoleRequest src out (some (if force then 15 else 29,raw)) [] pathStringTag :=
    ⟨m.meaning.oldRoles,m.meaning.newRoles,
     by simp only [m.seen,bind,Except.bind,m.meaning.originalRows],
     by simp only [m.meaning.read,bind,Except.bind,m.meaning.finalRows],m.meaning.roles⟩
  obtain ⟨_,_,os,os',visible⟩ := m.meaning.os
  have publish := I386Process.publish src out raw dest force pathStringTag #[file] dbg ⟨file⟩
    m.elf32 os os' visible m.names role.checked
  have enrolled : ordinaryI386Imports a src = some vals := by simp [ordinaryI386Imports,scope,before,Except.toOption]
  have noMips : linuxMips32 src=false := by simp [linuxMips32,m.machine]
  let packet : {r // r=ordinaryI386Imports a src} := ⟨_,rfl⟩
  have complete := finish src out raw m.before dest file force dbg packet enrolled imports m.seen profile noMips publish
  change flagFile a _ _ w = _
  unfold flagFile
  change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = _
  simp only [EST.bind,read,prints,Bool.false_and,Bool.false_eq_true,if_false,m.elf32,
    beq_self_eq_true,if_true,abi,scope,keep,Bool.not_false,Bool.and_self,value,
    Option.getD_some,opts,options,Option.getD_none]
  erw [edit']
  have present : (ordinaryI386Imports a src).isSome=true := by rw [enrolled]; rfl
  simp only [present,if_true,I386Process.cache (Or.inr m.meaning.cache),m.meaning.relocations,okIO,pureIO]
  change EST.bind (publishPathFile (pathArgs raw dest force #[file]) (opts dest force dbg) ⟨file⟩ src out none packet) pure w' = _
  rw [complete]
  cases h : output dest src out w' <;> simp only [EST.bind,h] <;> rfl


structure Published (src out : ByteArray) (text : String) (force : Bool) : Prop where
  package : PackageSet src out text.toUTF8 force src[7]!
  retained : Observations src out
  action : ∀ {dest file}, Names text dest file → Action src out text dest file force

private theorem published (m : OriginalMeaning src text.toUTF8 force src[7]! out)
    (profile : m.before.linuxI386 src=true) : Published src out text force where
  package := ⟨m.meaning.abi,m.meaning.oldRoles,m.meaning.newRoles,
    by simp only [m.seen,bind,Except.bind,m.meaning.originalRows],
    by simp only [m.meaning.read,bind,Except.bind,m.meaning.finalRows],m.meaning.roles⟩
  retained := ⟨m.meaning.importValues,m.meaning.objects,m.meaning.os,m.meaning.cache,
    m.meaning.relocations,m.before,m.meaning.final,m.seen,m.meaning.read,m.meaning.segments⟩
  action := by
    intro dest file n
    unfold Action
    have head : _root_.main (argv text dest file force) = runFlags (argv text dest file force) true := by
      cases force <;> simp only [argv,Bool.false_eq_true,↓reduceIte,List.nil_append,List.cons_append,
        main,ModeIngress.force_dash,ModeIngress.output_dash,Bool.not_true,Bool.false_and] <;> rfl
    rw [head]
    apply run_one_args (pathArgs text.toUTF8 dest force #[file]) _ true src dest file
      (fun _ => output dest src out) force
    · cases force <;> rfl
    · exact n.destName
    all_goals first | cases force <;> rfl | exact parsed n force | exact phase m profile dest file

/-- Only the original file is supplied to the allocator and role readers. -/
def standalone (src : ByteArray) (text : String) (force : Bool) :
    Except String {out // Published src out text force} := do
  let ⟨v,seen⟩ ← getRead (view src)
  let ⟨profile,cls,little,machine⟩ ← demand (v.linuxI386 src=true ∧ src[4]?=some 1 ∧ src[5]?=some 1 ∧
    (Format.mk false (src[5]?==some 2)).field src (Format.mk false (src[5]?==some 2)).header 0 .machine=3)
    "outside Linux i386"
  let h : Header src src[7]! :=
    ⟨v,src,seen,by simp [setClassOsAbi,pure,Except.pure],cls,little,machine⟩
  let result ← qualifiedAt h text.toUTF8 force
  return ⟨result.val,by
    obtain ⟨m⟩ := result.property
    have same := Except.ok.inj (m.seen.symm.trans seen)
    exact published m (same.symm ▸ profile)⟩
end OrdinaryI386
#print axioms OrdinaryI386.standalone
