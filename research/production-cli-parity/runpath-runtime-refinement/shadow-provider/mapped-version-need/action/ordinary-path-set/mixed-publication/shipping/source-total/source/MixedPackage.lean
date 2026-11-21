import WorldCommand
open Patchelf Elf ClassView StoredNeeded MappedRequirements VersionReference NeededReplacement CLI
namespace Mixed
private abbrev request := some (29,"$ORIGIN/a".toUTF8)
def PublishedPackage (src : ByteArray) : Prop :=
  ∃ dst s t, elect src = .ok (some s) ∧ elect dst = .ok (some t) ∧
    RoleRequest src dst request names stringRefTag ∧
    meaning (t.roles.map (·.requirements)) [] = meaning (s.roles.map (·.requirements)) names ∧
    (∀ r i, atOrdinal t [] r i = (atOrdinal s [] r i).map (mapBinding (rename names))) ∧
    ∀ (file : System.FilePath) (opts : Options) {w w' : Void IO.RealWorld},
      opts.forceRpath = false → IO.FS.readBinFile file w = .ok src w' →
      flagFile (args false) opts file w = (do
        Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
        written (opts.outputPath.getD file) dst
        if src != dst then warnKeptSymbol src dst) w'

def package (src : ByteArray) : Except String (PLift (PublishedPackage src)) := do
  let old := "libchoice.so".toUTF8
  let newName := "VER_2".toUTF8
  let ⟨world⟩ ← VersionWord.Joint.coveredWorld src old newName 4096
  let path ← sameRunpath src "$ORIGIN/a".toUTF8
  let ⟨v,viewed⟩ ← marked (view src)
  let ⟨s,elected⟩ ← marked (elect src)
  let some s := s | throw "missing mapped roles"
  let ⟨obs,read⟩ ← marked (interpret src)
  let ⟨(),fixed⟩ ← marked (fixedPath s request names)
  let ⟨e,ev⟩ ← marked (PathOccurrences.evidence src "$ORIGIN/a".toUTF8 false)
  let .registered none := e | throw "expected registered class path"
  if h : src[4]? = some 1 ∧ linuxMips32 src = false ∧ v.linuxI386 src = true ∧
    v.segments.all unobserved = true ∧
    effectivePairs names s.dependencies = [(old,newName)] then
    return ⟨by
      obtain ⟨_,⟨ss,sourceCache⟩,_,_,_,_,dst,st,selected,targetCache,_,viewEq,_⟩ := world
      have picked : foreignReplaceWithSpelling src names 4096 = .ok dst := selected
      obtain ⟨elf,foreign,abi,os,one⟩ := h
      have ⟨requested,t,other,startup,slots⟩ := winner_action src s names elected read one fixed picked
      refine ⟨dst,s,t,elected,other,requested,startup,slots,?_⟩
      intro file opts w w' mode srcRead
      exact world_write file opts srcRead mode elf foreign elected viewed abi read one fixed ev path
        ⟨ss,st,sourceCache,targetCache⟩ (os_empty viewed os) (os_empty (viewEq.trans viewed) os) picked⟩
  throw "outside default same-path and versioned provider source profile"

theorem package_useful (h : (package src).isOk) : PublishedPackage src := by
  cases r : package src with
  | ok p => exact p.down
  | error why => rw [r] at h; contradiction
end Mixed
#print axioms Mixed.package_useful
