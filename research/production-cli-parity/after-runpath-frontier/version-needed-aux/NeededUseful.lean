import NeededAuxiliary
import NeededWords

namespace Patchelf.Research.UsefulStoredNeeded
open Elf ClassView NeededFootprint StoredNeeded

abbrev Assignment := Value × ByteArray

/-- Keep the original word when possible, otherwise elect a joint source-pool code. -/
def representation (f : Format) (s : Site) (input : ByteArray) (old wanted : Value) :=
  if old = wanted then some input else (s.choose wanted.2).map (encode f s.word.len)

def Claimed (src : ByteArray) (opts : List Names) (f : Format) (s : Site) (a : Assignment) : Prop :=
  decode f s (s.word.bytes src) = .ok a.1 ∧
  representation f s (s.word.bytes src) a.1 (action opts a.1) = some a.2

theorem claimed_target (h : Claimed src opts f s a) : decode f s a.2 = .ok (action opts a.1) := by
  obtain ⟨orig,has⟩ := h
  have role : s.version = a.1.1 := by
    unfold decode at orig
    cases q : s.names (index f (s.word.bytes src)) with
    | none => simp [q] at orig
    | some n => exact congrArg Prod.fst (show (s.version,n) = a.1 by simpa [q] using orig)
  unfold representation at has
  split at has
  next eq =>
    rw [← Option.some.inj has,← eq]
    exact orig
  next =>
    cases c : s.choose (action opts a.1).2 with
    | none => simp [c] at has
    | some i =>
      simp [c] at has
      have mem : i ∈ s.codes := List.mem_of_find?_eq_some c
      have fit : i < 256 ^ s.word.len := by
        exact Nat.lt_of_lt_of_le (List.mem_range.mp mem) (Nat.min_le_right _ _)
      rw [← has]
      simp [decode,index_encode fit,Site.choose_sound c,role,action]

private def marked (r : Except String α) : Except String {a // r = .ok a} :=
  match r with | .ok a => .ok ⟨a,rfl⟩ | .error e => .error e

private theorem marked_ok (h : r = .ok x) : marked r = .ok ⟨x,h⟩ := by cases h; rfl

private def stored (o : Option α) : Except String {x // o = some x} :=
  match o with | some x => .ok ⟨x,rfl⟩ | none => .error "no common stored index for runtime and section names"

private theorem stored_ok (h : o = some x) : stored o = .ok ⟨x,h⟩ := by cases h; rfl

private def chooseWord (src : ByteArray) (opts : List Names) (f : Format) (s : Site) :
    Except String { a // Claimed src opts f s a } := do
  let ⟨v,h⟩ ← marked (decode f s (s.word.bytes src))
  let ⟨b,hb⟩ ← stored (representation f s (s.word.bytes src) v (action opts v))
  return ⟨(v,b),h,hb⟩

private theorem choose_claim (h : Claimed src opts f s a) : chooseWord src opts f s = .ok ⟨a,h⟩ := by
  rcases a with ⟨v,b⟩
  obtain ⟨hv,hb⟩ := h
  simp [chooseWord,marked_ok hv,stored_ok hb,Bind.bind,Except.bind,pure,Except.pure]

inductive Aligned (r : α → β → Prop) : List α → List β → Prop
  | nil : Aligned r [] []
  | cons : r a b → Aligned r as bs → Aligned r (a::as) (b::bs)

def writes (sites : List Site) (assignments : List Assignment) : Words :=
  List.zipWith (fun (s : Site) (a : Assignment) => (s.word,a.2)) sites assignments

def Useful (src : ByteArray) (opts : List Names) : Prop :=
  ∃ f sites aux ss assignments, (requirements src.size).run src = .ok (((f,sites),aux),ss) ∧
    Aligned (Claimed src opts f) sites assignments ∧ Licensed src (writes sites assignments) ss

private def assign (src : ByteArray) (opts : List Names) (f : Format) :
    (ss : List Site) → Except String {a // Aligned (Claimed src opts f) ss a}
  | [] => return ⟨[],.nil⟩
  | s::ss => do
    let ⟨a,h⟩ ← chooseWord src opts f s
    let ⟨as,hs⟩ ← assign src opts f ss
    return ⟨a::as,.cons h hs⟩

private theorem assign_claim (h : Aligned (Claimed src opts f) ss a) : assign src opts f ss = .ok ⟨a,h⟩ := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp [assign,choose_claim head,ih,Bind.bind,Except.bind,pure,Except.pure]

private theorem decoded (h : Aligned (Claimed src opts f) sites asgn)
    (realized : ∀ w ∈ writes sites asgn, w.1.bytes dst = w.2) :
    (sites.mapM (fun s => decode f s (s.word.bytes src)) = .ok (asgn.map Prod.fst)) ∧
    (sites.mapM (fun s => decode f s (s.word.bytes dst)) = .ok ((asgn.map Prod.fst).map (action opts))) := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s a ss more head _ ih =>
    have m := ih (fun w hw => realized w (List.mem_cons_of_mem _ hw))
    have word := realized (s.word,a.2) (List.mem_cons_self)
    simp [List.mapM_cons,head.1,word,claimed_target head,m.1,m.2,Bind.bind,Except.bind,pure,Except.pure]

def interpret (file : ByteArray) : Except String (List Value × VersionRequirements) := do
  let (((f,sites),aux),_) ← (requirements file.size).run file
  return (← sites.mapM fun s => decode f s (s.word.bytes file),aux)

def Effect (src dst : ByteArray) (opts : List Names) : Prop :=
  ∃ old aux, interpret src = .ok (old,aux) ∧ interpret dst = .ok (old.map (action opts),aux)

def set (src : ByteArray) (opts : List Names) : Except String {dst // Useful src opts ∧ Effect src dst opts} := do
  let ⟨(((f,sites),aux),ss),shapeSrc⟩ ← marked ((requirements src.size).run src)
  let ⟨a,hs⟩ ← assign src opts f sites
  let ws := writes sites a
  if lic : Licensed src ws ss then
    let out := emit src ws
    have shapeDst := (requirements src.size).replay (dst := out) shapeSrc (fun _ h => emit_read lic h)
    have reads := decoded (src := src) hs (dst := out) (fun _ h => emit_word lic h)
    return ⟨out,⟨f,sites,aux,ss,a,shapeSrc,hs,lic⟩,a.map Prod.fst,aux,by
      simp [interpret,shapeSrc,reads.1,Bind.bind,Except.bind,pure,Except.pure],by
      simp [interpret,out,shapeDst,reads.2,Bind.bind,Except.bind,pure,Except.pure]⟩
  else throw "conflicting byte assignments or protected source reads"

theorem useful (h : Useful src opts) : ∃ r, set src opts = .ok r := by
  obtain ⟨f,sites,aux,ss,a,shapeSrc,hs,lic⟩ := h
  simp [set,marked_ok shapeSrc,assign_claim hs,lic,Bind.bind,Except.bind,pure,Except.pure]

theorem accepts_iff : (set src opts).isOk ↔ Useful src opts := by
  constructor
  · intro h
    cases e : set src opts with
    | error err => simp [e,Except.isOk,Except.toBool] at h
    | ok r => exact r.property.1
  · intro h
    obtain ⟨r,run⟩ := useful h
    simp [run,Except.isOk,Except.toBool]

end Patchelf.Research.UsefulStoredNeeded
