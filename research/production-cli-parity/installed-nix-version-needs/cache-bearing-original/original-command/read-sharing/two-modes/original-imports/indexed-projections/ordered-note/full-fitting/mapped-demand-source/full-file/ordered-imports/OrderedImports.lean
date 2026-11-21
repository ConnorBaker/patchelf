import DefinitionFrame
import ImportFrame
import ImportTotal
import Dirty
import MappedNameCells
import VersionEffects
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds CacheVersions VersionSupport
namespace OrderedImports
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
abbrev Agree (a b : Except String α) := ∃ v, a=.ok v ∧ b=.ok v

/-- The demand list may truncate both input lists. A matching entry is consumed at each rank. -/
private theorem zip_agree (xs : List α) (ys : List β)
    (f : α × δ → Except String γ) (g : β × δ → Except String γ)
    (sz : xs.length = ys.length)
    (agree : ∀ x y, (x,y) ∈ xs.zip ys → ∀ d, Agree (f (x,d)) (g (y,d))) (ds : List δ) :
    Agree ((xs.zip ds).mapM f) ((ys.zip ds).mapM g) := by
  induction xs generalizing ys ds with
  | nil => cases ys <;> simp_all [Agree,pure,Except.pure]
  | cons x xs ih =>
    cases ys with
    | nil => simp at sz
    | cons y ys =>
      cases ds with
      | nil => exact ⟨[],by simp [pure,Except.pure],by simp [pure,Except.pure]⟩
      | cons d ds =>
        obtain ⟨a,ha,hb⟩ := agree x y (by simp) d
        obtain ⟨as,ta,tb⟩ := ih ys (by simpa using sz) (fun i j h => agree i j (by simp [h])) ds
        exact ⟨a::as,by simp [ha,ta];rfl,by simp [hb,tb];rfl⟩

/-- Original byte reads and byte authority at the proposed mapping, before any writes. -/
def Window (src : ByteArray) (ws : Words) (v w : View) (r t : PathNameRole) (addr n : Nat) : Prop :=
  ∃ s, w.runtimeOrigin (some t.layers) src addr n = .ok s ∧
    v.runtimeBytes (some r.layers) src addr n = .ok (s.bytes src) ∧ Licensed src ws [s]

theorem Window.read (h : Window src ws v w r t addr n) :
    Agree (v.runtimeBytes (some r.layers) src addr n) (w.runtimeBytes (some t.layers) (emit src ws) addr n) := by
  obtain ⟨s,origin,before,perm⟩ := h
  exact ⟨_,before,(RuntimePathStop.mappedBytes ((RuntimePathStop.sameOrigin ..).trans origin)).trans
    (congrArg Except.ok (emit_read perm (by simp)))⟩

structure Cells (src : ByteArray) (ws : Words) (s t : PathNameSource) (r u : PathNameRole) : Prop where
  symbols : u.symbols = r.symbols
  uses : u.uses = r.uses
  coords : roots u = roots r
  oldDefs : defRoots r = #[]
  newDefs : defRoots u = #[]
  backed : ∃ sym ver,
    dynamicValue (roots r) 6 "ambiguous import coordinate" "missing import coordinate" = .ok sym ∧
    dynamicValue (roots r) 0x6ffffff0 "ambiguous import coordinate" "missing import coordinate" = .ok ver ∧
    ∀ a ∈ r.uses, (∃ name, (selectedNames r)[a.2.2]? = some (some name)) ∧
      Window src ws s.view t.view r u (sym+a.2.2*s.view.format.symbol.size) s.view.format.symbol.size ∧
      Window src ws s.view t.view r u (ver+a.2.2*2) 2

theorem Cells.agree (h : Cells src ws s t r u) (fmt : t.view.format=s.view.format) (d : List Demand) :
    Agree (roleImports src s.view r d) (roleImports (emit src ws) t.view u d) := by
  obtain ⟨sym,ver,hs,hv,rights⟩ := h.backed
  have local0 := local_absent src s.view r h.oldDefs
  have local1 := local_absent (emit src ws) t.view u h.newDefs
  have get {a b : Except String ByteArray} (q : Agree a b) : Succeeds a ∧ b=a := by
    obtain ⟨v,x,y⟩ := q
    exact ⟨⟨v,x⟩,y.trans x.symm⟩
  have symRead := fun i hi => get (rights i hi).2.1.read
  have verRead := fun i hi => get (rights i hi).2.2.read
  obtain ⟨x,ok⟩ := imports_ok src s.view r d sym ver hs hv local0 fun i hi =>
    ⟨(rights i hi).1,(symRead i hi).1,(verRead i hi).1⟩
  have eqn := role_frame src (emit src ws) s.view t.view r u d fmt h.symbols h.uses h.coords sym ver hs hv
    (fun i hi => (symRead i hi).2) (fun i hi => (verRead i hi).2) (local1.trans local0.symm)
  exact ⟨x,ok,eqn.trans ok⟩

structure Resources (src : ByteArray) (ws : Words) (s t : PathNameSource) : Prop where
  format : t.view.format=s.view.format
  worlds : s.worlds.length=t.worlds.length
  paired : ∀ w u, (w,u) ∈ s.worlds.zip t.worlds → w.1=u.1 ∧ w.2.length=u.2.length ∧
    ∀ r v, (r,v) ∈ w.2.zip u.2 → Cells src ws s t r v

theorem Resources.imports (h : Resources src ws s t) (d : Meaning) :
    Agree (importsAt src s d) (importsAt (emit src ws) t d) := by
  unfold importsAt
  apply zip_agree _ _ _ _ h.worlds
  intro w u mem arg
  obtain ⟨page,length,each⟩ := h.paired _ _ mem
  obtain ⟨a,old,new⟩ := zip_agree w.2 u.2
    (fun p => roleImports src s.view p.1 p.2) (fun p => roleImports (emit src ws) t.view p.1 p.2)
    length (fun r v hr ds => (each r v hr).agree h.format ds) arg.2
  exact ⟨(w.1,a),congrArg (fun m : Except String _ => do return (w.1,←m)) old,
    by rw [page];exact congrArg (fun m : Except String _ => do return (u.1,←m)) new⟩

theorem Resources.check (h : Resources src ws s t)
    (a : atSource src s=.ok ds) (b : atSource (emit src ws) t=.ok ds) :
    check src s (emit src ws) t=.ok () := by
  obtain ⟨imports,old,new⟩ := h.imports ds
  unfold PathVersionNeeds.check
  split
  · rfl
  · simp [compareReadings,a,b,old,new,need,bind,Except.bind,pure,Except.pure]
end OrderedImports
#print axioms OrderedImports.Resources.check
