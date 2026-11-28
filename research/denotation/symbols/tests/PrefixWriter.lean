import SpellingBatch
import IntervalAssignments
import Batteries.Tactic.OpenPrivate
import Editor.SymbolRename

open Editor Editor.Dynamic Editor.Header ElfTheory IntervalAssignments
open private Image image Image.placementReads Image.ss Image.metadata Image.references Reference Operand
  Operand.role Operand.index Reference.name Reference.toOperand from Editor.Dynamic

namespace PrefixWriter

def put (a : Entry × ByteArray) := (a.1.file.pos,a.2)
def fits (src : ByteArray) (ss : Array Entry) (a : Entry × ByteArray) :=
  a.2.size == a.1.file.len && ss.all (fun t =>
    t.base == a.1.base || t.kind == 8 || preserves src [t.file] [put a])

theorem writer_from (source : image src = .ok v)
    (aperture : Image.placementReads v src k = .ok (mem,spans))
    (owners : ∀ a ∈ assignments, fits src (Image.ss v) a = true)
    (frame : preserves src (Image.metadata v ++ spans) (assignments.map put) = true) :
    Dynamic.writeSymbolTables src assignments k = .ok (emit src (assignments.map put)) := by
  unfold Dynamic.writeSymbolTables
  rw [source]
  simp only [Bind.bind, Except.bind,aperture]
  generalize (if k then "symbol version" else "symbol hash") = owner
  have visit : assignments.mapM (m := Except String) (fun (s,raw) => do
      let w := (s.file.pos,raw)
      Dynamic.require (fits src (Image.ss v) (s,raw)) (owner ++ " has another section owner")
      return w) = .ok (assignments.map put) := by
    clear frame
    induction assignments with
    | nil => rfl
    | cons a as ih =>
      obtain ⟨s,b⟩ := a
      have yes := owners (s,b) (.head _)
      specialize ih (fun a m => owners a (.tail _ m))
      rw [List.mapM_cons,ih]
      simp [yes,Dynamic.require,put,bind,Except.bind,pure,Except.pure]
  simp only [fits,put,bind,Except.bind] at visit
  rw [visit]
  simp [frame,Dynamic.require,pure,Except.pure]

def originalLicense (src : ByteArray) (assignments : List (Entry × ByteArray)) (extra : List Area) :
    Except String {held : List Area // (∀ a ∈ extra, a ∈ held) ∧ IntervalAssignments.feasible src (assignments.map put) held ∧
      Dynamic.writeSymbolTables src assignments false = .ok (emit src (assignments.map put))} := do
  let ⟨v,source⟩ ← Dynamic.witness (image src)
  let ⟨(_,spans),aperture⟩ ← Dynamic.witness (Image.placementReads v src false)
  let held := Image.metadata v ++ spans
  if ho : assignments.all (fits src (Image.ss v)) then
    if h : IntervalAssignments.feasible src (assignments.map put) (held ++ extra) then
      have kept : preserves src (held ++ extra) (assignments.map put) := by
        have license := h
        simp only [IntervalAssignments.feasible,Bool.and_eq_true] at license
        exact license.2
      have frame : preserves src held (assignments.map put) := by
        exact List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun a ha =>
          (List.all_eq_true.mp (List.all_eq_true.mp kept x hx)) a (List.mem_append_left extra ha)
      return ⟨held ++ extra,(fun _ m => List.mem_append_right _ m),h,writer_from source aperture (List.all_eq_true.mp ho) frame⟩
  throw "source changes observed storage"


/-- Original bounded symbol, dynamic and version-name readings, using their selected indices. -/
def originalRoles (src : ByteArray) : Except String (List (Nat × Dynamic.Role × ByteArray)) := do
  let rs ← Image.references (← image src) src
  return rs.map fun r => (Operand.index (Reference.toOperand r), Operand.role (Reference.toOperand r), Reference.name r)
/-- A single materialized pool satisfies the complete list of original-index name
    readings. Other assigned hash packets are installed, and all held areas are framed. -/
theorem batch {pool : Area} {roles : List (Nat × ByteArray)}
    (license : feasible src ws held) (packet : (pool.pos,Spelling.pool 0 pool.len value) ∈ ws)
    (compatible : roles.all fun (i,n) => SpellingBatch.allows pool.len i n value) :
    let out := emit src ws
    (∀ r ∈ roles, Indirect.spelling (pool.bytes out) r.1 = some r.2) ∧
    (∀ w ∈ ws, (site w).bytes out = w.2) ∧ (∀ a ∈ held, a.bytes out = a.bytes src) := by
  obtain ⟨_,written,kept⟩ := realizes license
  have size : (Spelling.pool 0 pool.len value).size = pool.len := by simp [Spelling.pool]
  have atPool : pool.bytes (emit src ws) = Spelling.pool 0 pool.len value := by
    simpa [site,size] using written _ packet
  refine ⟨fun r hr => ?_,written,kept⟩
  rw [atPool]
  exact SpellingBatch.reads (List.all_eq_true.mp compatible r hr)

/-- Check original spelling, storage and owner conditions, then publish once.
    The result also identifies the output of the existing ordinary table writer. -/
def install (src : ByteArray) (pool : Entry) (roles : List (Nat × ByteArray)) (value : Nat → UInt8)
    (hashes : List (Entry × ByteArray)) (extra : List Area) :
    let assignments := (pool,Spelling.pool 0 pool.file.len value)::hashes
    Except String {out : ByteArray // writeSymbolTables src assignments false = .ok out ∧
      (∀ r ∈ roles, Indirect.spelling (pool.file.bytes out) r.1 = some r.2) ∧
      (∀ w ∈ assignments.map put, (site w).bytes out = w.2) ∧ (∀ a ∈ extra, a.bytes out = a.bytes src)} := do
  if compatible : roles.all (fun (i,n) => SpellingBatch.allows pool.file.len i n value) then
    let assignments := (pool,Spelling.pool 0 pool.file.len value)::hashes
    let ⟨_held,included,license,writer⟩ ← originalLicense src assignments extra
    have result := batch license (pool := pool.file) (roles := roles)
      (show (pool.file.pos,Spelling.pool 0 pool.file.len value) ∈ assignments.map put from .head _) compatible
    return ⟨_,writer,result.1,result.2.1,fun a ha => result.2.2 a (included a ha)⟩
  else throw "incompatible bounded spelling"

end PrefixWriter
