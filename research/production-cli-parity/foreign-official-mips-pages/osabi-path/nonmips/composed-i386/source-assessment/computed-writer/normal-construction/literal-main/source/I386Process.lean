import I386Order
import I386Publish
import I386Class
import I386Roles
import OrderMain
import AbiCompact
import AbiLiteralChars
open Patchelf Elf ClassView StoredNeeded CLI GroupDispatch ClassLiteral
namespace I386Process
set_option smartUnfolding false
set_option maxHeartbeats 800000

/-- This is the conclusion of the inner realization theorem. It is deliberately
    separate from whatever condition that theorem establishes on an original file. -/
structure Realization (src text out : ByteArray) (force : Bool) (code : UInt8) where
  original : View
  finalView : View
  staged : ByteArray
  elf32 : src[4]? = some 1
  little : src[5]? = some 1
  machine : (Format.mk false (src[5]? == some 2)).field src
      (Format.mk false (src[5]? == some 2)).header 0 .machine = 3
  originalRead : view src = .ok original
  stage : setClassOsAbi original src code = .ok staged
  edit : ∃ effect, PoolAppend.Direct.construct staged text (if force then 15 else 29) 4096 = .ok ⟨out,effect⟩
  imports : Imports src out=.ok ()
  cache : out = src ∨ (∃ s, (noRuntimeCache src.size).run src = .ok ((),s)) ∧
    (∃ t, (noRuntimeCache out.size).run out = .ok ((),t))
  abi : out[7]? = some code
  objects : ∃ vals, i386PathObjects src = .ok vals ∧ i386PathObjects out = .ok vals
  relocs : retainRuntimeRelocations src out = .ok ()
  os : ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads out = .ok b ∧ (a==b)=true
  names : pathNameSource src = .ok none
  finalRead : view out = .ok finalView
  before : List Refs
  after : List Refs
  readBefore : original.stringRoles src pathStringTag = .ok before
  readAfter : finalView.stringRoles out pathStringTag = .ok after
  count : before.length = after.length
  each : ∀ pair ∈ before.zip after, retained pair.2 = retained pair.1 ∧
    paths pair.2 = wanted pair.1 (if force then 15 else 29) text

theorem Realization.reader (r : Realization src text out force code) :
    checkPathStringRoles src out (some (if force then 15 else 29,text)) [] pathStringTag = .ok () := by
  unfold checkPathStringRoles
  simp only [r.elf32,r.little,beq_self_eq_true,bne,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,if_false,r.originalRead,bind,Except.bind,pure,Except.pure]
  split <;> simp [r.readBefore,r.finalRead,r.readAfter,roleRequest r.count r.each]

/-- Literal normal command with the real handler retained for a different file read,
    plus a real write and fresh-output chmod when the source matches. -/
def Action (src out : ByteArray) (text abi dest file : String) (force order : Bool) : Prop :=
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ dbg, flagFile (ordered order text.toUTF8 abi dest force #[file]) (opts dest force dbg)
      ⟨file⟩ = (IO.FS.readBinFile ⟨file⟩ >>= next dbg)) ∧
    _root_.main (command order text abi dest file force) = runOne file (fun dbg bytes =>
      if bytes = src then output dest out else next dbg bytes)

theorem process (r : Realization src text.toUTF8 out force abi.encode) (n : Names text dest file)
    (plain : name.startsWith "@" = false) (clean : name.contains '�' = false)
    (parse : flagAbi name = pure abi) (order : Bool) :
    Action src out text name dest file force order := by
  apply mainAction n plain clean order force src _
  intro dbg w u read
  rw [classEntry _ _ _ _ _ _ _ _ _ _ _ read r.elf32 r.little r.machine]
  obtain ⟨_,old,new⟩ := r.objects
  obtain ⟨_,step⟩ := r.edit
  rw [classPhase _ _ _ _ _ _ _ _ _ _ _ _ parse r.originalRead r.stage step r.cache r.abi old new r.relocs r.imports]
  obtain ⟨_,_,oldOs,newOs,visible⟩ := r.os
  exact congrFun (publish _ _ _ _ _ _ _ _ _ r.elf32 oldOs newOs visible r.names r.reader) u

/-- The outer implication does not define, or grant, an independently useful source domain. -/
theorem fromSource {Ready : ByteArray → ByteArray → Bool → UInt8 → Prop}
    (realize : ∀ s t f c, Ready s t f c → ∃ out, Nonempty (Realization s t out f c))
    (linux : Bool) (n : Names text dest file)
    (ready : Ready src text.toUTF8 force (if linux then 3 else 0)) :
    ∃ out, ∀ order, Action src out text (if linux then "Linux" else "SYSV") dest file force order := by
  obtain ⟨out,⟨r⟩⟩ := realize _ _ _ _ ready
  refine ⟨out,?_⟩
  cases linux
  · exact process (abi := OsAbi.ofByte 0) r n sysvChars.1 sysvChars.2 sysv
  · exact process (abi := OsAbi.ofByte 3) r n linuxChars.1 linuxChars.2 GroupDispatch.linux
end I386Process
#print axioms I386Process.fromSource
