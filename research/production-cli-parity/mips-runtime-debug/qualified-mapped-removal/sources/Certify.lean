import Join
namespace Patchelf.Elf.ClassView.MipsRemoval
open StoredNeeded MipsPrelude
private def selected (q : Except String α) : Except String {x // q = .ok x} :=
  match q with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e

private def require (p : Prop) [Decidable p] (err : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error err

def admit (src : ByteArray) : Except String (Available src) := do
  let ⟨spelling⟩ ← _root_.MipsRemoval.spelling
  let source ← Primary.capture src InputName
  let ⟨p,prepared⟩ ← selected (prepare src [InputName] false)
  let ⟨license⟩ ← require (Licensed src p.words p.reads) "conflicting source compaction"
  let ⟨worlds,election⟩ ← selected (phtWorlds source.v (fields source.v src source.v.pht.pos) .both)
  let geom ← MipsPrelude.capture src p.words source.v worlds source.header election
  let ⟨resources⟩ ← captureRoles src p.words InputName source.v worlds
  let ⟨old,observed⟩ ← selected (source.v.mipsRoles src false)
  let ⟨linked⟩ ← require ((source.refs == edit p.linked) = true) "physical table contains requested dependency"
  let ⟨change⟩ ← require (agrees old old = false) "no mapped-only removal required"
  let ⟨compatible⟩ ← require (agrees old (old.map (applyWorld edit)) = true) "conflicting expectations at shared page geometry"
  let ⟨mips⟩ ← require (linuxMips32 src = true) "requires Linux MIPS32"
  let ⟨foreign⟩ ← require ((src[4]? == some 1 || src[5]? == some 2) = true) "expected foreign command dispatch"
  match ready : _root_.MipsRemoval.gates src p.words with
  | .error e => throw e
  | .ok _ => return ⟨spelling,source,p,prepared,license,worlds,geom,resources,old,observed,
                    linked,change,compatible,mips,foreign,by rw [ready];rfl⟩

structure Certified (src : ByteArray) where
  bytes : ByteArray
  effect : ∃ a : Available src,
    bytes = emit src a.p.words ∧ removeMappedMips src [InputName] false = .ok bytes ∧
    view bytes = .ok a.source.v ∧ a.source.v.dynamicStrings bytes = .ok a.source.refs ∧
    a.source.v.mipsRoles bytes false = .ok (a.old.map (applyWorld edit))
  process : ∀ w, _root_.MipsRemoval.Reached src w →
    main _root_.MipsRemoval.argv w = _root_.MipsRemoval.command bytes w

def certified (src : ByteArray) : Except String (Certified src) := do
  let a ← admit src
  have ⟨mapped,v,refs,roles,_,_⟩ := a.effects
  return ⟨emit src a.p.words,⟨a,rfl,mapped,v,refs,roles⟩,a.public⟩

def checkFile (src dst : System.FilePath) : IO Unit := do
  let c ← IO.ofExcept (certified (← IO.FS.readBinFile src))
  IO.FS.writeBinFile dst c.bytes
end Patchelf.Elf.ClassView.MipsRemoval
