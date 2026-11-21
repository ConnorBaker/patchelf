import ProviderPlan
import RetryBinding
import NominalSpellingEffect
import NoteByUse
import OutputFrame
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement ClassView.NeededRoleRows VersionWord.Joint
namespace ProviderSource
set_option linter.unusedSimpArgs false
abbrev rawAction (ps : List Names) (r : StringRefs) := r.map fun (k,n) => (k,if k==1 then rename ps n else n)
def rawCheck (src out : ByteArray) (old : List StringRefs) (ps : List Names) : Except String Unit := do
  let after ← if out == src then pure old else (← view out).stringRoles out pathStringTag
  need (after == old.map (rawAction ps)) "replacement changes retained dynamic strings"
structure Evidence (src : ByteArray) (ps : List Names) (s : Source) (before : List StringRefs) where
  ws : Words
  target : Source
  oldRead : (do (← view src).stringRoles src pathStringTag) = .ok before
  newRead : (do (← view (emit src ws)).stringRoles (emit src ws) pathStringTag) = .ok (before.map (rawAction ps))
  alt : providerPathSpelling src none ps (fun out => rawCheck src out before ps) = .ok (emit src ws)
  emitted : elect (emit src ws) = .ok (some target)
  nominal : Effect src (emit src ws) ps
  objs : s.objectData = target.objectData
  versions : (rolesMeaning s.view.format s.roles ps == rolesMeaning target.view.format target.roles []) = true
  ops : retainForeignOperands src (emit src ws) = .ok ()
  rel : retainRuntimeRelocations src (emit src ws) = .ok ()
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def evidence (src : ByteArray) (ps : List Names) (o : Owner src) (codes : List Nat) :
    Except String ((before : List StringRefs) × Evidence src ps o.source before) := do
  let some ⟨ws,plan⟩ := Feasibility.providerExact src none ps o.source true codes | throw "no licensed original provider coordinates"
  let ⟨vld⟩ ← needProof (Licensed src ws []) "invalid index assignment"
  let p ← MixedStorage.whole src ws o vld
  let ⟨before,oldRead⟩ ← record (do (← view src).stringRoles src pathStringTag)
  let ⟨action⟩ ← needProof (p.nine = before.map (rawAction ps)) "projected names differ"
  let s := o.source
  let t := p.target
  let ⟨v⟩ ← needProof (s.view.format.wide = t.view.format.wide ∧ s.view.format.msb = t.view.format.msb ∧
    (s.objectData == t.objectData) = true ∧ (s.roles.map (MixedStorage.rawBasis ps) == t.roles.map (MixedStorage.rawBasis [])) = true)
    "unequal original and projected version fields"
  have fmt : s.view.format = t.view.format := by
    have extF (a b : Format) (h : a.wide=b.wide) (m : a.msb=b.msb) : a=b := by cases a; cases b; simp_all
    exact extF _ _ v.1 v.2.1
  have ver := MixedStorage.sameFromBasis s t fmt (eq_of_beq v.2.2.1) (eq_of_beq v.2.2.2)
  let ⟨eff⟩ ← nominalEffect src ws ps vld
  let ⟨n,nb,na⟩ ← NoteSelectors.checked src ws
  let ⟨ok⟩ ← needProof (roleNotesCacheFree n = true ∧ s.view.linuxI386 src = true) "cached or non-i386 source"
  have ops : retainForeignOperands src (emit src ws) = .ok () := by
    by_cases same : (src == emit src ws) = true
    · simp [retainForeignOperands,same,pure,Except.pure]
    · simp [retainForeignOperands,same,o.header,show o.source.view.linuxI386 src = true from ok.2,
        p.retained,nb,na,bind,Except.bind,pure,Except.pure]
  have fresh := p.nineRead.trans (congrArg Except.ok action)
  have ck : rawCheck src (emit src ws) before ps = .ok () := by
    unfold rawCheck
    by_cases same : (emit src ws == src) = true
    · have h := eq_of_beq same
      rw [h,oldRead] at fresh
      have eq : (before == before.map (rawAction ps)) = true := beq_iff_eq.mpr (Except.ok.inj fresh)
      simp [same,eq,need,bind,Except.bind,pure,Except.pure]
    · simp only [if_neg same]
      cases h : view (emit src ws) with
      | error e => simp [h,bind,Except.bind] at fresh
      | ok v =>
        simp only [h,bind,Except.bind] at fresh
        simp [fresh,need,bind,Except.bind,pure,Except.pure]
  return ⟨before,ws,t,oldRead,fresh,by
    obtain ⟨owners,vs,h1,h2⟩ := eff
    have nom : checkObservation true (owners.map (StoredNeeded.action ps),vs) (emit src ws) = .ok () := by
      simp [checkObservation,h2,bind,Except.bind,pure,Except.pure]
    simp [providerPathSpelling,o.elected,plan,p.elected,show (o.source.objectData == p.target.objectData &&
      rolesMeaning o.source.view.format o.source.roles ps == rolesMeaning p.target.view.format p.target.roles []) = true from ver,
      h1,nom,ck,ops,nb,ok.1,need,bind,Except.bind,pure,Except.pure],
    p.elected,eff,eq_of_beq v.2.2.1,(Bool.and_eq_true_iff.mp ver).2,ops,p.retained⟩
end ProviderSource
