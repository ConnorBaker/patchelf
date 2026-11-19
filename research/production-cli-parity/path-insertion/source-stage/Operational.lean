import SourceStage
import Singleton
import Room
namespace Patchelf.Research.SourceStage
open Elf ClassView ProductionInsertion

private instance : ReflBEq ByteArray where
  rfl := by intro b; cases b with | mk data => change (data == data)=true; simp

structure Input where
  v : View
  dyn : ClassView.Section
  pool : ClassView.Section
  ds : Nat
  di : Nat
  load : Nat
  strtab : Nat
  strsz : Nat
  refs : Array (Nat × ByteArray)

def Input.prog (a : Input) (src : ByteArray) (i : Nat) :=
  a.v.format.field src a.v.format.program (a.v.phBase i)
def Input.cut (a : Input) (src : ByteArray) := a.prog src a.load .offset+a.prog src a.load .fileSize
def Input.virt (a : Input) (src : ByteArray) := a.prog src a.load .address+a.prog src a.load .fileSize
def Input.align (a : Input) (src : ByteArray) := max 1 (a.v.format.field src a.v.format.sectionTable (a.v.shBase a.ds) .alignment)
def Input.pos (a : Input) (src : ByteArray) := Layout.roundUp (a.cut src) (a.align src)
def Input.payload (a : Input) (src text : ByteArray) := a.pool.file.bytes src ++ text.push 0
def Input.addr (a : Input) (src : ByteArray) := a.virt src+a.pos src-a.cut src
def Input.extra (a : Input) (src text : ByteArray) := a.pos src+(a.payload src text).size-a.cut src
def Input.area (a : Input) (src text : ByteArray) : Span := ⟨a.cut src,a.extra src text⟩
def Input.virtualArea (a : Input) (src text : ByteArray) : Span := ⟨a.virt src,a.extra src text⟩
def Input.ids (a : Input) (src : ByteArray) :=
  (Array.range (a.dyn.file.len/a.v.format.dynamic.size)).takeWhile
    (fun i => a.v.format.field src a.v.format.dynamic (a.dyn.file.pos+i*a.v.format.dynamic.size) .tag != 0)
def Input.placement (a : Input) (src text : ByteArray) (tag : Nat) : PathPlacement :=
  ⟨a.ds,a.load,a.dyn.file,a.strtab,a.strsz,(a.ids src).size,a.pos src,a.addr src,
   (a.payload src text).size,a.pool.file.len,a.prog src a.load .fileSize+a.extra src text,tag⟩

/-- All guards before the existing scalar stage; every query is on source. -/
structure Gates (a : Input) (src text : ByteArray) (tag pageSize : Nat) : Prop where
  parsed : view src = .ok a.v
  dynamic : a.v.section src ".dynamic" = .ok a.dyn
  pool : a.v.section src ".dynstr" = .ok a.pool
  poolIndex : uniqueIndex a.v.sections (· == a.pool) "dynamic string pool" = .ok a.ds
  strings : a.v.dynamicStrings src = .ok a.refs
  pathTag : tag = 15 ∨ tag = 29
  noPath : tag != 1 → a.refs.any (fun (key,_) => key == 15 || key == 29) = false
  noCache : (a.v.section src ".note.nixos.ldcache").isOk = false
  nonempty : text.isEmpty = false
  runtime : runtimeStrings a.v src = .ok a.refs
  ownership : (a.ds == a.dyn.link && a.pool.kind == 3 && a.dyn.kind == 6 &&
    a.ds != a.v.names && a.pool.file.len > 0 && src[a.pool.file.pos+a.pool.file.len-1]? == some 0) = true
  dynamicIndex : uniqueIndex a.v.segments (·.kind == 2) "runtime DYNAMIC" = .ok a.di
  dynamicExtent : (a.prog src a.di .offset == a.dyn.file.pos && a.prog src a.di .address == a.dyn.addr &&
    a.prog src a.di .fileSize == a.dyn.file.len) = true
  loadIndex : (a.v.segments.zipIdx.filterMap fun (p,i) =>
    if p.kind == 1 && a.pool.addr ≥ a.prog src i .address &&
      a.pool.addr+a.pool.file.len ≤ a.prog src i .address+p.file.len &&
      p.file.pos+a.pool.addr == a.pool.file.pos+a.prog src i .address then some i else none) = #[a.load]
  loadShape : (a.prog src a.load .fileSize == a.prog src a.load .memorySize &&
    a.prog src a.load .flags &&& 6 == 4) = true
  prior : (a.v.ehdr.pos+a.v.ehdr.len ≤ a.cut src && a.v.pht.pos+a.v.pht.len ≤ a.cut src) = true
  alignment : a.addr src % a.align src = 0
  wordFit : a.virt src+a.extra src text ≤ 256^a.v.format.word
  room : ZeroRoom a.v src (a.area src text)
  foreign : ∀i < a.v.segments.size, i != a.load → a.prog src i .kind == 1 →
    ∀g ∈ [max 1 pageSize,max (max 1 pageSize) (max (a.prog src a.load .alignment) (a.prog src i .alignment))],
    (a.virtualArea src text).overlaps ⟨a.prog src i .address/g*g,
      Layout.roundUp (a.prog src i .address+a.prog src i .memorySize) g-a.prog src i .address/g*g⟩ = false
  page : Layout.roundUp (a.virt src) (max 1 pageSize) = Layout.roundUp (a.virt src+a.extra src text) (max 1 pageSize)
  spare : a.v.format.checkSpare src a.dyn.file (a.ids src).size = .ok ()
  strtab : uniqueIndex (a.ids src) (fun i => a.v.format.field src a.v.format.dynamic
    (a.dyn.file.pos+i*a.v.format.dynamic.size) .tag == 5) "DT_STRTAB" = .ok a.strtab
  strsz : uniqueIndex (a.ids src) (fun i => a.v.format.field src a.v.format.dynamic
    (a.dyn.file.pos+i*a.v.format.dynamic.size) .tag == 10) "DT_STRSZ" = .ok a.strsz
  coordinates : (a.v.format.field src a.v.format.dynamic (a.dyn.file.pos+a.strtab*a.v.format.dynamic.size) .value == a.pool.addr &&
    a.v.format.field src a.v.format.dynamic (a.dyn.file.pos+a.strsz*a.v.format.dynamic.size) .value == a.pool.file.len) = true

/-- The exact remaining production consumer, after the ordinary source stage. -/
def checkedOutput (a : Input) (src text : ByteArray) (tag : Nat) (staged : ByteArray) : Except String ByteArray := do
  let target := copyPool (a.payload src text) staged (a.pos src)
  let checked ← view target
  let target ← repairMipsRldMap a.v src checked target
  let fresh ← checked.dynamicStrings target
  need (fresh == a.refs.push (tag,text) && (← runtimeStrings checked target) == fresh) "dynamic readback differs"
  for i in [:a.v.segments.size] do
    let some old := a.v.segments[i]? | throw "source segment"
    if old.kind != 0 && old.kind != 1 && old.kind != 2 && old.kind != 3 && old.kind != 6 && old.kind != 0x6474e552 then
      let some new := checked.segments[i]? | throw "target segment"
      need (old.file.bytes src == new.file.bytes target) "retained segment bytes differ"
  return target

private theorem checkedRange (n : Nat) (f : Nat → Unit → Except String (ForInStep Unit))
    (each : ∀i : Fin n,f i () = .ok (.yield ())) : forIn [:n] () f = .ok () := by
  have loop (xs : List Nat) (inside : ∀i ∈ xs,i<n) : forIn xs () f = .ok () := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.forIn_cons,each ⟨i,inside i (by simp)⟩]
      exact ih (fun j hj => inside j (by simp [hj]))
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ (fun i hi => by simpa [Std.Legacy.Range.size] using hi)

private theorem map_throw {α β : Type} (f : α → β) (e : String) :
    (f <$> (throw e : Except String α)) = Except.error e := rfl

private theorem bind_continue {α β : Type} {m : Except String α} {f g : α → Except String β}
    (same : ∀x,f x=g x) : (m >>= f) = (m >>= g) := congrArg (m >>= ·) (funext same)

private theorem ok_pure {α : Type} (x : α) : (Except.ok x : Except String α) = pure x := rfl

private theorem ok_bind {α β : Type} (x : α) (f : α → Except String β) :
    ((Except.ok x) >>= f) = f x := rfl

private theorem match_bind {α β : Type} (x : Except String α) (f : α → Except String β) :
    Except.map.match_1 (fun _ => Except String β) x Except.error f = (x >>= f) := by
  cases x <;> rfl

private theorem singleton_case {α : Sort u} (n : Nat) (f : Nat → α) (g : Array Nat → α) :
    uniqueIndex.match_3 (fun _ => α) #[n] f g = f n := rfl

theorem ordinary_equation (a : Input) (src text : ByteArray) (tag pageSize : Nat) (keepOld : Bool)
    (g : Gates a src text tag pageSize) :
    insertDynamicString src text tag false none pageSize keepOld = (do
      let staged ← originalStage a.v src (a.placement src text tag) a.pool (a.payload src text)
      checkedOutput a src text tag staged) := by
  delta insertDynamicString
  rw [g.parsed]
  dsimp only [Bind.bind,Except.bind]
  rw [g.dynamic]
  dsimp only [Bind.bind,Except.bind]
  rw [g.pool]
  dsimp only [Bind.bind,Except.bind]
  rw [g.poolIndex]
  dsimp only [Bind.bind,Except.bind]
  rw [g.strings]
  dsimp only [Bind.bind,Except.bind]
  have ne : (tag != 1) = true := by rcases g.pathTag with h | h <;> subst tag <;> decide
  rw [if_pos ne]
  rw [show need (!a.refs.any (fun (key,_)=>key==15 || key==29)) "search path already present" = .ok () by rw [g.noPath ne]; rfl]
  dsimp only [Except.bind]
  rw [g.noCache]
  dsimp only [Bool.not_false,need,ite_true,Pure.pure,Except.pure,Except.bind]
  rw [g.nonempty]
  rw [g.runtime]
  dsimp only [Except.bind]
  rw [show (a.refs == a.refs) = true from beq_self_eq_true _]
  rw [g.ownership]
  rw [g.dynamicIndex]
  dsimp only [Except.bind]
  simp (config := {iota := false}) only [Bool.not_false,Bool.false_and,ite_true]
  dsimp only [Except.bind]
  rw [show (a.v.format.field src a.v.format.program (a.v.phBase a.di) .offset == a.dyn.file.pos &&
    a.v.format.field src a.v.format.program (a.v.phBase a.di) .address == a.dyn.addr &&
    a.v.format.field src a.v.format.program (a.v.phBase a.di) .fileSize == a.dyn.file.len)=true from g.dynamicExtent]
  simp (config := {iota := false}) only [ite_true]
  dsimp only [Except.bind]
  rw [show (a.v.segments.zipIdx.filterMap fun (p,i) =>
    if p.kind == 1 && a.pool.addr ≥ a.v.format.field src a.v.format.program (a.v.phBase i) .address &&
      a.pool.addr+a.pool.file.len ≤ a.v.format.field src a.v.format.program (a.v.phBase i) .address+p.file.len &&
      p.file.pos+a.pool.addr == a.pool.file.pos+a.v.format.field src a.v.format.program (a.v.phBase i) .address then some i else none)=#[a.load] from g.loadIndex]

  simp (config := {iota := false}) only [Bool.false_eq_true,ite_false]
  rw [singleton_case]
  rw [show (a.v.format.field src a.v.format.program (a.v.phBase a.load) .fileSize == a.v.format.field src a.v.format.program (a.v.phBase a.load) .memorySize &&
    a.v.format.field src a.v.format.program (a.v.phBase a.load) .flags &&& 6 == 4)=true from g.loadShape]
  simp (config := {iota := false}) only [ite_true]
  dsimp only [Except.bind]

  have prior := g.prior
  dsimp only [Input.cut,Input.prog] at prior
  erw [prior]
  simp (config := {iota := false}) only [ite_true]
  dsimp only [Except.bind]
  have alignment : (a.addr src % a.align src == 0)=true := beq_iff_eq.mpr g.alignment
  dsimp only [Input.addr,Input.virt,Input.pos,Input.cut,Input.align,Input.prog] at alignment
  erw [alignment]
  simp (config := {iota := false}) only [ite_true]
  dsimp only [Except.bind]
  have wordFit : decide (a.virt src+a.extra src text ≤ 256^a.v.format.word)=true := decide_eq_true g.wordFit
  dsimp only [Input.virt,Input.extra,Input.pos,Input.cut,Input.align,Input.prog,Input.payload] at wordFit
  erw [wordFit]
  simp (config := {iota := false}) only [ite_true]
  dsimp only [Except.bind]
  have room := zero_room a.v src src (a.area src text) (max 1 pageSize) g.room
  dsimp only [Input.area,Input.extra,Input.pos,Input.cut,Input.align,Input.prog,Input.payload] at room
  erw [room]
  dsimp only [Except.bind]
  rw [checkedRange]
  · dsimp only [Except.bind]
    have page : (Layout.roundUp (a.virt src) (max 1 pageSize) == Layout.roundUp (a.virt src+a.extra src text) (max 1 pageSize))=true := beq_iff_eq.mpr g.page
    erw [page]
    simp (config := {iota := false}) only [ite_true]
    dsimp only [Except.bind]
    erw [g.spare]
    dsimp only [Except.bind]
    erw [g.strtab]
    dsimp only [Except.bind]
    erw [g.strsz]
    dsimp only [Except.bind]
    rw [g.coordinates]
    simp (config := {iota := false}) only [ite_true]
    dsimp only [Except.bind]
    have singleton := single_move a.v src a.ds (a.pos src) (a.addr src) (a.payload src text).size a.pool (a.payload src text)
    simp only [bind_pure] at singleton
    dsimp only [Input.pos,Input.addr,Input.cut,Input.virt,Input.align,Input.prog,Input.payload] at singleton
    erw [singleton]
    unfold originalStage Input.placement
    simp only [Input.pos,Input.addr,Input.cut,Input.virt,Input.align,Input.prog,Input.payload,Input.extra,Input.ids]
    simp only [match_bind,bind_assoc]
    simp only [ok_pure,pure_bind,Nat.add_zero,single_copy]
    apply bind_continue
    intro b1
    apply bind_continue
    intro b2
    apply bind_continue
    intro b3
    apply bind_continue
    intro b4
    apply bind_continue
    intro b5
    apply bind_continue
    intro b6
    apply bind_continue
    intro staged
    unfold checkedOutput
    simp only [copyPool,Input.payload,Input.pos,Input.cut,Input.align,Input.prog,need]
    apply bind_continue
    intro checked
    apply bind_continue
    intro target
    apply bind_continue
    intro fresh
    apply bind_continue
    intro runtime
    apply bind_continue
    intro accepted
    apply congrArg (fun f : Nat → Unit → Except String (ForInStep Unit) =>
      (fun _ => target) <$> forIn [:a.v.segments.size] () f)
    funext i u
    cases old : a.v.segments[i]? with
    | none => rfl
    | some p =>
      by_cases active : (p.kind != 0 && p.kind != 1 && p.kind != 2 && p.kind != 3 &&
        p.kind != 6 && p.kind != 0x6474e552)=true
      · simp only [if_pos active]
        cases next : checked.segments[i]? <;> rfl
      · simp only [if_neg active,pure_bind]

  · intro i
    by_cases active : (i.val != a.load && a.prog src i.val .kind == 1)=true
    · have ne : (i.val != a.load)=true := (Bool.and_eq_true_iff.mp active).1
      have kind : (a.prog src i.val .kind == 1)=true := (Bool.and_eq_true_iff.mp active).2
      have first := g.foreign i i.isLt ne kind (max 1 pageSize) (by simp)
      have second := g.foreign i i.isLt ne kind (max (max 1 pageSize) (max (a.prog src a.load .alignment) (a.prog src i .alignment))) (by simp)
      dsimp only [Input.virtualArea,Input.virt,Input.extra,Input.pos,Input.cut,Input.align,Input.prog,Input.payload] at active first second
      rw [if_pos active]
      simp only [List.forIn_cons,List.forIn_nil,first,second,Bool.not_false,ite_true]
      rfl
    · have inactive : (i.val != a.load && a.prog src i.val .kind == 1)=false := Bool.eq_false_iff.mpr active
      dsimp only [Input.prog] at inactive
      rw [inactive]
      rfl
