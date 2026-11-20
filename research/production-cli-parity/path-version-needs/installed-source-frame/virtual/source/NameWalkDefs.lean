import Patchelf.Elf.PathSymbolNames
namespace Patchelf.Elf.ClassView.NameWalk
abbrev E := Except String
def Both (r : α → β → Prop) (x : E α) (y : E β) :=
  ∃ a b, x = .ok a ∧ y = .ok b ∧ r a b
theorem bindBoth (r : α → β → Prop) {k : α → E γ} {l : β → E δ}
    (h : Both r x y) (step : ∀ a b, r a b → Both s (k a) (l b)) :
    Both s (x >>= k) (y >>= l) := by
  rcases h with ⟨a,b,rfl,rfl,h⟩; exact step a b h
theorem loop (r : α → β → Prop) (xs : List γ) {f : γ → α → E (ForInStep α)}
    {g : γ → β → E (ForInStep β)}
    (step : ∀ x ∈ xs, ∀ a b, r a b → ∃ c d, f x a = .ok (.yield c) ∧
      g x b = .ok (.yield d) ∧ r c d) (start : r a b) :
    Both r (forIn xs a f) (forIn xs b g) := by
  induction xs generalizing a b with
  | nil => exact ⟨_,_,rfl,rfl,start⟩
  | cons x xs ih =>
    rcases step x (by simp) a b start with ⟨c,d,p,q,h⟩
    simpa only [List.forIn_cons,p,q,bind,Except.bind] using ih (fun y hy => step y (by simp [hy])) h

abbrev World := Nat × List LoadPages × List Nat
abbrev Rs := Array (Nat × Nat)
abbrev Sections := Array PathNameRole × DeclaredSymbolNames
abbrev Worlds := List (Nat × List PathNameRole)
def syms (ws : Worlds) := ws.map fun (p,rs) => (p,rs.map PathNameRole.symbols)
def active (f : Format) (bs : ByteArray) : Bool :=
  !(f.wide && !f.msb) || bs.size < f.header.size ||
    f.field bs f.header 0 .machine != 183 || f.field bs f.header 0 .kind != 3
structure Fixed (v : View) (f : Format) (bs : ByteArray) (ws : List World) : Prop where
  format : identify (bs.extract 0 16) = .ok f
  activeFile : active f bs = false
  viewOK : view bs = .ok v
  worlds : phtWorlds v (fun i => f.field bs f.program (v.phBase i)) .both = .ok ws

def linkedOk (f : Format) (bs : ByteArray) (sec pool : Section) : Prop :=
  ∃ rows refs, f.rows bs ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok rows ∧
    pathRoleStrings (pool.file.bytes bs) rows = .ok refs
structure SectionsKeep (v : View) (f : Format) (a b : ByteArray) : Prop where
  linked : ∀ sec ∈ v.sections, (sec.kind == 11 || sec.kind == 6) = true →
    ∃ pool, v.sections[sec.link]? = some pool ∧
    (sec.file.within a.size && pool.file.within a.size) = true ∧
    (sec.file.within b.size && pool.file.within b.size) = true ∧
    (if sec.kind == 11 then Both Eq (StoredRunpath.names f (sec.file.bytes a) (pool.file.bytes a))
      (StoredRunpath.names f (sec.file.bytes b) (pool.file.bytes b))
     else linkedOk f a sec pool ∧ linkedOk f b sec pool)

abbrev tableNames (f : Format) (v : View) (bs : ByteArray) (layers : List LoadPages)
    (addr n : Nat) (pool : ByteArray) : E (Array (Option ByteArray)) := do
  StoredRunpath.names f (← v.runtimeBytes (some layers) bs addr n) pool
def bounds (c : RuntimeNameCounts64) := [c.sysvDeclared,c.sysvExports,c.gnuExports,some c.rela,some c.jmprel]

structure ActiveRole (f : Format) (v : View) (a b : ByteArray) (layers : List LoadPages)
    (ra rb : Rs) (pa pb : ByteArray) where
  addr : Nat
  counts : RuntimeNameCounts64
  addrA : dynamicValue ra 6 "ambiguous runtime symbols" "missing runtime symbols" = .ok addr
  addrB : dynamicValue rb 6 "ambiguous runtime symbols" "missing runtime symbols" = .ok addr
  countA : v.runtimeNameCounts64 a layers ra = .ok counts
  countB : v.runtimeNameCounts64 b layers rb = .ok counts
  stride : (bounds counts).any (fun n => n.any (· > 0)) = true →
    dynamicValue ra 11 "ambiguous runtime symbol stride" "missing runtime symbol stride" = .ok f.symbol.size ∧
    dynamicValue rb 11 "ambiguous runtime symbol stride" "missing runtime symbol stride" = .ok f.symbol.size
  sect : ∀ sec ∈ v.sections.filter (fun s => s.kind == 11 && s.addr == addr),
    Both Eq (tableNames f v a layers addr sec.file.len pa) (tableNames f v b layers addr sec.file.len pb)
  bound : ∀ n, some n ∈ bounds counts →
    Both Eq (tableNames f v a layers addr (n*f.symbol.size) pa) (tableNames f v b layers addr (n*f.symbol.size) pb)

structure RolePair (f : Format) (v : View) (a b : ByteArray) (layers : List LoadPages) (origin : Nat) where
  rowsA : Rs
  rowsB : Rs
  addrA : Nat
  addrB : Nat
  dynA : v.mappedDynamic a layers origin = .ok (addrA,rowsA)
  dynB : v.mappedDynamic b layers origin = .ok (addrB,rowsB)
  extentA : ∃ e, (v.dynamicExtents a origin)[0]? = some e
  extentB : ∃ e, (v.dynamicExtents b origin)[0]? = some e
  poolA : ByteArray
  poolB : ByteArray
  readA : ∃ p, v.mappedPool a layers rowsA = .ok (p,poolA)
  readB : ∃ p, v.mappedPool b layers rowsB = .ok (p,poolB)
  refsA : ∃ x, pathRoleStrings poolA rowsA = .ok x
  refsB : ∃ x, pathRoleStrings poolB rowsB = .ok x
  present : rowsA.any (fun r => r.1 == 6) = rowsB.any (fun r => r.1 == 6)
  names : rowsA.any (fun r => r.1 == 6) = true → Nonempty (ActiveRole f v a b layers rowsA rowsB poolA poolB)

end Patchelf.Elf.ClassView.NameWalk
