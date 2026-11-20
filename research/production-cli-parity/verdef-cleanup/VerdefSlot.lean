import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Research.VerdefPath
open Elf Elf.ClassView
private instance : ReflBEq ByteArray where
  rfl := by intro b; cases b with | mk data => change (data == data)=true; simp
private instance : ReflBEq Span where
  rfl := by intro s; change (s.pos == s.pos && s.len == s.len)=true; simp
structure Input where
  v : View
  dyn : ClassView.Section
  pool : ClassView.Section
  ds : Nat
  dy : Nat
  active : Array (Nat × Nat)
  index : Nat
  old : ByteArray
  refs : Array (Nat × ByteArray)
  defs : VersionDefinitions
  symIndex : Nat
  syms : ClassView.Section

def Input.row (a : Input) (src : ByteArray) (j : Nat) :=
  a.v.format.field src a.v.format.dynamic (a.dyn.file.pos+j*a.v.format.dynamic.size)
def Input.start (a : Input) (src : ByteArray) := a.row src a.index .value
def Input.oldTag (a : Input) (src : ByteArray) := a.row src a.index .tag
def Input.strings (a : Input) (src : ByteArray) := a.pool.file.bytes src
def Input.stop (a : Input) (src : ByteArray) := a.start src+a.old.size
def Input.hits (a : Input) (src : ByteArray) (n : Nat) :=
  occurrenceStart (a.strings src) (a.start src) ≤ n && n ≤ a.stop src
def Input.window (a : Input) (src : ByteArray) : Span :=
  ⟨a.pool.file.pos+a.start src,a.old.size+1⟩
def Input.output (a : Input) (src text : ByteArray) :=
  rewritePathRange src (a.window src).pos ((a.window src).pos+a.old.size) text

/-- Independent finite source profile for the real fitting, same-tag GNU VERDEF path. -/
structure Gates (a : Input) (src text : ByteArray) (force : Bool) : Prop where
  source : view src = .ok a.v
  dynamic : a.v.section src ".dynamic" = .ok a.dyn
  pool : a.v.section src ".dynstr" = .ok a.pool
  poolIndex : uniqueIndex a.v.sections (· == a.pool) "string pool" = .ok a.ds
  dynamicIndex : uniqueIndex a.v.sections (· == a.dyn) "DYNAMIC" = .ok a.dy
  active : a.v.format.rows src a.dyn.file = .ok a.active
  pathIndex : uniqueIndex a.active (fun (k,_) => k == 15 || k == 29) "active search path" = .ok a.index
  original : (StringTable.mk (a.strings src)).lookup (a.start src) = some a.old
  sameTag : (a.oldTag src == (if force then 15 else 29)) = true
  nonempty : 0 < text.size
  shorter : text.size < a.old.size
  different : (a.old == text) = false
  cache : (!(a.v.section src ".note.nixos.ldcache").isOk) = true
  backing : a.v.backing src a.pool.addr a.pool.file.len = .ok a.pool.file
  owner : (a.dyn.link == a.ds && a.ds != a.v.names) = true
  refs : a.v.dynamicStrings src = .ok a.refs
  runtime : runtimeStrings a.v src = .ok a.refs
  start : 0 < a.start src
  definitionsPresent : a.v.sections.any (·.kind == 0x6ffffffd) = true
  definitions : a.v.versionDefinitions src = .ok a.defs
  names : (!a.defs.names.any fun (off,_) => a.hits src off) = true
  symbols : uniqueIndex a.v.sections (fun s => s.kind == 11) "dynamic symbol table" = .ok a.symIndex
  symbolRow : a.v.sections[a.symIndex]? = some a.syms
  symbolBacking : ∀ entry ∈ a.active.toList, entry.1 = 6 →
    a.v.backing src entry.2 a.syms.file.len = .ok a.syms.file
  symbolOwner : ∀ entry ∈ a.active.toList, entry.1 = 6 →
    (a.syms.link == a.ds && a.syms.addr == entry.2) = true
  activeConsumers : ∀ entry ∈ a.active.toList, (entry.1 != 0x6ffffffe) = true
  rows : ∀ j < a.dyn.file.len/a.v.format.dynamic.size, j ≠ a.index →
    (if a.row src j .tag == 1 || a.row src j .tag == 14 ||
        a.row src j .tag == 15 || a.row src j .tag == 29 then
      !a.hits src (a.row src j .value)
     else knownPathConsumerFor (a.v.format.field src a.v.format.header 0 .machine)
        (DynTag.decodeU64 (a.row src j .tag).toUInt64) ||
       (verdefTag (a.row src j .tag) && j < a.active.size)) = true
  linked : ∀ j < a.v.sections.size, ∃ s, a.v.sections[j]? = some s ∧
    ((s.link == a.ds && j != a.dy) = true → j ≠ a.defs.index →
    (s.kind == 2 || s.kind == 11) = true ∧
    s.file.len % a.v.format.symbol.size = 0 ∧
    ∀ k < s.file.len/a.v.format.symbol.size,
      (!a.hits src (a.v.format.field src a.v.format.symbol
        (s.file.pos+k*a.v.format.symbol.size) .name)) = true)
  window : (!(a.window src).overlaps a.v.ehdr && !(a.window src).overlaps a.v.sht &&
    !(a.window src).overlaps a.v.pht && a.v.exclusive (a.window src) (some a.pool)) = true

def checked (a : Input) (src text : ByteArray) : Except String ByteArray := do
  let out := a.output src text
  let target ← view out
  let expected := a.refs.map fun (key,val) => (key,if key == a.oldTag src then text else val)
  need ((← target.dynamicStrings out) == expected && (← runtimeStrings target out) == expected)
    "replacement readback differs"
  need (a.defs.retained (← target.versionDefinitions out)) "version-definition readback differs"
  return out

private theorem checkedRange (n : Nat) (f : Nat → Unit → Except String (ForInStep Unit))
    (each : ∀ i : Fin n, f i () = .ok (.yield ())) : forIn [:n] () f = .ok () := by
  have loop (xs : List Nat) (inside : ∀ i ∈ xs, i<n) : forIn xs () f = .ok () := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.forIn_cons,each ⟨i,inside i (by simp)⟩]
      exact ih (fun j hj => inside j (by simp [hj]))
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ (fun i hi => by simpa [Std.Legacy.Range.size] using hi)

private theorem checkedArray (xs : Array α) (f : α → Unit → Except String (ForInStep Unit))
    (each : ∀ x ∈ xs.toList, f x () = .ok (.yield ())) : forIn xs () f = .ok () := by
  rw [←Array.forIn_toList]
  have loop (ys : List α) (inside : ∀ x ∈ ys, x ∈ xs.toList) : forIn ys () f = .ok () := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.forIn_cons,each y (inside y (by simp))]
      exact ih (fun z hz => inside z (by simp [hz]))
  exact loop _ (fun _ h => h)

private theorem finish_unit {m : Except String Unit} (same : m = .ok ()) :
    (do m; pure ()) = (.ok () : Except String Unit) := by rw [same]; rfl

private def activeCheck (a : Input) (src : ByteArray) : Except String Unit :=
  forIn a.active () fun (code,value) _ => do
    if code == 6 then
      let ix ← uniqueIndex a.v.sections (fun s => s.kind == 11) "dynamic symbol table"
      let some syms := a.v.sections[ix]? | throw "symbol section index"
      need (syms.link == a.ds && syms.addr == value &&
        (← a.v.backing src value syms.file.len) == syms.file) "runtime symbol owner differs"
    need (code != 0x6ffffffe && (!verdefTag code || (some a.defs).isSome))
      "version-table observers require allocating writer"
    pure (.yield ())

private theorem active_checked (g : Gates a src text force) : activeCheck a src = .ok () := by
  unfold activeCheck
  apply checkedArray
  intro entry member
  rcases entry with ⟨code,value⟩
  dsimp only []
  have allowed := g.activeConsumers (code,value) member
  by_cases six : code = 6
  · subst code
    simp only [show (6 == 6) = true from rfl,ite_true]
    simp only [g.symbols,Bind.bind,Except.bind,g.symbolRow]
    have back := g.symbolBacking (6,value) member rfl
    have owner := g.symbolOwner (6,value) member rfl
    simp only [back,owner,beq_self_eq_true,need,
      ite_true,Pure.pure,Except.pure,Option.isSome_some,Bool.or_true,allowed,Bool.and_true]
  · simp only [show (code == 6) = false from beq_eq_false_iff_ne.mpr six,Bool.false_eq_true,ite_false,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Option.isSome_some,Bool.or_true,
      Bool.and_true,allowed,need,ite_true]

private def rowCheck (a : Input) (src : ByteArray) : Except String Unit :=
  forIn [:a.dyn.file.len/a.v.format.dynamic.size] () fun j _ => do
    if j != a.index then
      let code := a.row src j .tag
      if code == 1 || code == 14 || code == 15 || code == 29 then
        need (!a.hits src (a.row src j .value)) "shared dynamic string"
      else
        need (knownPathConsumerFor (a.v.format.field src a.v.format.header 0 .machine)
          (DynTag.decodeU64 code.toUInt64) ||
          (verdefTag code && (some a.defs).isSome && j < a.active.size)) "unknown dynamic consumer"
    pure (.yield ())

private theorem rows_checked (g : Gates a src text force) : rowCheck a src = .ok () := by
  unfold rowCheck
  apply checkedRange
  intro j
  by_cases same : j.val = a.index
  · simp [same,Pure.pure,Except.pure,Bind.bind,Except.bind]
  · have h := g.rows j.val j.isLt same
    simp only [Option.isSome_some,Bool.and_true]
    split
    · split
      · simp_all [need,Pure.pure,Except.pure,Bind.bind,Except.bind]
      · simp_all [need,Pure.pure,Except.pure,Bind.bind,Except.bind]
    · simp_all

private def sectionCheck (a : Input) (src : ByteArray) : Except String Unit :=
  forIn [:a.v.sections.size] () fun j _ => do
    let some s := a.v.sections[j]? | throw "section index"
    if s.link == a.ds && j != a.dy then
      if (some a.defs).any (·.index == j) then pure (.yield ()) else do
        need (s.kind == 2 || s.kind == 11) "uninterpreted linked string consumer"
        let schema := a.v.format.symbol
        need (s.file.len % schema.size == 0) "partial symbol table"
        for k in [:s.file.len/schema.size] do
          need (!a.hits src (a.v.format.field src schema (s.file.pos+k*schema.size) .name))
            "shared symbol name"
        pure (.yield ())
    else pure (.yield ())

private theorem sections_checked (g : Gates a src text force) : sectionCheck a src = .ok () := by
  unfold sectionCheck
  apply checkedRange
  intro j
  obtain ⟨s,read,guard⟩ := g.linked j.val j.isLt
  rw [read]
  dsimp only []
  split
  · rename_i linked
    by_cases selected : j.val = a.defs.index
    · simp [selected,Pure.pure,Except.pure]
    · obtain ⟨kind,whole,names⟩ := guard linked selected
      simp only [Option.any,show (a.defs.index == j.val) = false from
        beq_eq_false_iff_ne.mpr (Ne.symm selected),Bool.false_eq_true,ite_false,kind,need,ite_true,
        Bind.bind,Except.bind,Pure.pure,Except.pure,whole,Nat.beq_eq_true_eq]
      have finish {m : Except String Unit} (h : m = .ok ()) :
          (m >>= fun _ => pure (.yield ())) = (.ok (.yield ()) : Except String (ForInStep Unit)) := by rw [h]; rfl
      apply finish
      apply checkedRange
      intro k
      simp only [names k.val k.isLt,ite_true,]
  · rfl

theorem equation (a : Input) (src text : ByteArray) (force : Bool)
    (g : Gates a src text force) : replaceSlot src text force = checked a src text := by
  unfold replaceSlot
  rw [g.source]
  dsimp only [Bind.bind,Except.bind]
  rw [g.dynamic]
  dsimp only [Bind.bind,Except.bind]
  rw [g.pool]
  dsimp only [Bind.bind,Except.bind]
  rw [g.poolIndex]
  dsimp only [Bind.bind,Except.bind]
  rw [g.dynamicIndex]
  dsimp only [Bind.bind,Except.bind]
  rw [g.active]
  dsimp only [Bind.bind,Except.bind]
  rw [g.pathIndex]
  dsimp only [Bind.bind,Except.bind]
  have lookup := g.original
  dsimp only [Input.strings,Input.start,Input.row] at lookup
  rw [lookup]
  dsimp only []
  simp only [g.different,Bool.false_and,Bool.false_eq_true,ite_false,Pure.pure,Except.pure]
  have tag := g.sameTag
  dsimp only [Input.oldTag,Input.row] at tag
  rw [tag]
  simp only [need,ite_true,Pure.pure,Except.pure]
  rw [g.cache]
  simp only [ite_true,]
  rw [g.backing]
  dsimp only [Bind.bind,Except.bind]
  rw [g.owner]
  simp only [BEq.rfl,Bool.true_and,ite_true,]
  rw [g.refs]
  dsimp only [Bind.bind,Except.bind]
  rw [g.runtime]
  simp only [beq_self_eq_true,ite_true,]
  have fit : (decide (a.start src > 0) && decide (text.size ≤ a.old.size)) = true := by
    simp only [g.start,(Nat.le_of_lt g.shorter),decide_true,Bool.and_self]
  dsimp only [Input.start,Input.row] at fit
  erw [fit]
  simp only [ite_true,]
  rw [g.definitionsPresent]
  simp only [ite_true]
  rw [g.definitions]
  dsimp only [Bind.bind,Except.bind]
  have names := g.names
  dsimp only [Input.hits,Input.strings,Input.start,Input.stop,Input.row] at names
  erw [names]
  simp only [ite_true,]
  change (do activeCheck a src; rowCheck a src; sectionCheck a src; _) = _
  rw [active_checked g,rows_checked g,sections_checked g]
  dsimp only [Bind.bind,Except.bind]
  have window := g.window
  dsimp only [Input.window,Input.start,Input.row] at window
  erw [window]
  simp only [ite_true,]
  rfl

end Patchelf.Research.VerdefPath
