import RankedProvider
import RenameGoal
import RetryBinding
import NominalSpellingEffect
import NoteByUse
import OutputFrame
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement ClassView.NeededRoleRows VersionWord.Joint
namespace ProviderSource
set_option linter.unusedSimpArgs false
theorem registered (o : Owner src) (ids : src[4]? = some 1 ∧ src[5]? = some 1)
    (hs : observeRows src = .ok before) :
    providerCheck? src ps = some (fun out => callback src out none before ps) := by
  simp only [observeRows,o.header,bind,Except.bind] at hs
  simp [providerCheck?,ids.1,ids.2,o.header,o.pages,hs,callback,rawAction,guard,Except.toOption,Option.bind,pure]

structure Evidence (src : ByteArray) (path : Option ByteArray) (ps : List Names) (s : Source) (before : List MixedStorage.Part) where
  ws : Words
  target : Source
  after : List MixedStorage.Part
  oldRead : observeRows src = .ok before
  newRead : observeRows (emit src ws) = .ok after
  good : goal path ps before after = true
  alt : providerPathSpelling src path ps (fun out => callback src out path before ps) true = .ok (emit src ws)
  emitted : elect (emit src ws) = .ok (some target)
  nominal : Effect src (emit src ws) ps
  objs : s.objectData = target.objectData
  versions : (rolesMeaning s.view.format s.roles ps == rolesMeaning target.view.format target.roles []) = true
  ops : retainForeignOperands src (emit src ws) = .ok ()
  rel : retainRuntimeRelocations src (emit src ws) = .ok ()
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option maxHeartbeats 1000000 in
def evidence (src : ByteArray) (path : Option ByteArray) (ps : List Names) (o : Owner src) (left right : Nat) (codes : List Nat) :
    Except String ((before : List MixedStorage.Part) × Evidence src path ps o.source before) := do
  let some ⟨ws,plan⟩ := ranked src path ps o.source path.isNone true left right codes | throw "no licensed original provider coordinates"
  let ⟨vld⟩ ← needProof (Licensed src ws []) "invalid index assignment"
  let p ← MixedStorage.whole src ws o vld
  let ⟨before,oldRead⟩ ← record (observeRows src)
  let ⟨action⟩ ← needProof (goal path ps before p.nine = true) "projected names differ"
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
  have ck := callback_ok oldRead p.nineRead action
  return ⟨before,ws,t,p.nine,oldRead,p.nineRead,action,by
    obtain ⟨owners,vs,h1,h2⟩ := eff
    have nom : checkObservation true (owners.map (StoredNeeded.action ps),vs) (emit src ws) = .ok () := by
      simp [checkObservation,h2,bind,Except.bind,pure,Except.pure]
    simp [providerPathSpelling,o.elected,plan,p.elected,show (o.source.objectData == p.target.objectData &&
      rolesMeaning o.source.view.format o.source.roles ps == rolesMeaning p.target.view.format p.target.roles []) = true from ver,
      h1,nom,ck,ops,nb,ok.1,need,bind,Except.bind,pure,Except.pure],
    p.elected,eff,eq_of_beq v.2.2.1,(Bool.and_eq_true_iff.mp ver).2,ops,p.retained⟩
end ProviderSource
