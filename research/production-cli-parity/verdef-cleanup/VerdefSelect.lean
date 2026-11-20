import Patchelf.Elf.VersionDefinitions
namespace Patchelf.Research.VerdefPath
open Elf ClassView

structure Frame (src dst : ByteArray) (cut : Span) : Prop where
  size : dst.size = src.size
  outside : ∀ i, i < cut.pos ∨ cut.pos+cut.len ≤ i → dst[i]? = src[i]?

def Apart (a b : Span) : Prop := a.pos+a.len ≤ b.pos ∨ b.pos+b.len ≤ a.pos

private theorem loop_congr {m : Type → Type} [Monad m] {α β : Type} (xs : List α) (x : β)
    (f g : α → β → m (ForInStep β)) (step : ∀ a ∈ xs, ∀ b, f a b = g a b) :
    forIn xs x f = forIn xs x g := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons]
    rw [step a (by simp)]
    congr 1
    funext r
    cases r with
    | done => rfl
    | yield b => exact ih b (fun z hz => step z (by simp [hz]))

private theorem range_congr {m : Type → Type} [Monad m] {β : Type} (n : Nat) (x : β)
    (f g : Nat → β → m (ForInStep β)) (step : ∀ i < n, ∀ b, f i b = g i b) :
    forIn [:n] x f = forIn [:n] x g := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop_congr _ _ _ _ (fun i hi => step i (by simpa [Std.Legacy.Range.size] using hi))

theorem read_frame (f : Format) (a b : ByteArray) (pos width : Nat)
    (same : ∀ j < width, a[pos+j]? = b[pos+j]?) : f.read a pos width = f.read b pos width := by
  unfold Format.read
  congr 2
  apply range_congr
  intro i hi k
  have j : f.digit width (width-1-i) < width := by unfold Format.digit; split <;> omega
  dsimp only
  rw [same _ j]


private theorem locations (schema : Schema) (slot : Slot) (base : Nat) :
    base ≤ (schema.locate slot base).pos ∧
    (schema.locate slot base).pos+(schema.locate slot base).len ≤ base+schema.size := by
  induction schema generalizing base with
  | nil => simp [Schema.locate,Schema.size]
  | cons x xs ih =>
    rcases x with ⟨label,width⟩
    by_cases h : (label == slot) = true
    · simp [Schema.locate,h,Schema.size]
    · have next := ih (base+width)
      simp only [Schema.locate,h,Bool.false_eq_true,if_false,Schema.size,List.map_cons,List.sum_cons]
      simp only [Schema.size] at next
      constructor <;> omega

theorem Frame.field (fr : Frame src dst cut) (f : Format) (schema : Schema) (base : Nat)
    (apart : Apart ⟨base,schema.size⟩ cut) : f.field dst schema base = f.field src schema base := by
  funext slot
  apply read_frame
  intro j hj
  apply fr.outside
  have bounds := locations schema slot base
  unfold Apart at apart
  dsimp only at apart
  omega

theorem Frame.window (fr : Frame src dst cut) (span : Span) (inside : span.pos+span.len ≤ src.size)
    (apart : Apart span cut) : span.bytes dst = span.bytes src := by
  apply (ByteArray.extract_eq_extract_iff_getElem (by simpa [fr.size] using inside) inside).2
  intro i hi
  have h := fr.outside (span.pos+i) (by unfold Apart at apart; omega)
  have hd : span.pos+i < dst.size := by rw [fr.size]; omega
  have hs : span.pos+i < src.size := by omega
  simpa only [getElem?_pos dst (span.pos+i) hd,getElem?_pos src (span.pos+i) hs,Option.some.injEq] using h

theorem Frame.programs (fr : Frame src dst cut) (v : View)
    (apart : Apart ⟨v.pht.pos,v.segments.size*v.format.program.size⟩ cut)
    (i : Fin v.segments.size) :
    v.format.field dst v.format.program (v.phBase i) = v.format.field src v.format.program (v.phBase i) := by
  apply fr.field
  unfold Apart View.phBase at *
  dsimp only at *
  have hi := Nat.mul_le_mul_right v.format.program.size (show i.val+1 ≤ v.segments.size from i.isLt)
  simp only [Nat.add_mul,Nat.one_mul] at hi
  omega

theorem Frame.backing (fr : Frame src dst cut) (v : View)
    (apart : Apart ⟨v.pht.pos,v.segments.size*v.format.program.size⟩ cut) (va n : Nat) :
    v.backing dst va n = v.backing src va n := by
  unfold View.backing
  apply congrArg (· >>= _)
  apply range_congr
  intro i hi acc
  simp only [fr.programs v apart ⟨i,hi⟩,fr.size]

theorem Frame.rows (fr : Frame src dst cut) (f : Format) (dyn : Span)
    (apart : Apart dyn cut) : f.rows dst dyn = f.rows src dyn := by
  have fields (i : Nat) (hi : i < dyn.len/f.dynamic.size) :
      f.field dst f.dynamic (dyn.pos+i*f.dynamic.size) = f.field src f.dynamic (dyn.pos+i*f.dynamic.size) := by
    apply fr.field
    have lim := Nat.mul_le_mul_right f.dynamic.size (show i+1 ≤ dyn.len/f.dynamic.size from hi)
    have floor := Nat.div_mul_le_self dyn.len f.dynamic.size
    simp only [Nat.add_mul,Nat.one_mul] at lim
    unfold Apart at *
    dsimp only at *
    omega
  unfold Format.rows
  simp only [fr.size]
  split
  · simp only [pure_bind]
    apply congrArg (· >>= _)
    apply range_congr
    intro i hi acc
    rw [fields i hi]
  · rfl

theorem Frame.section (fr : Frame src dst cut) (v : View) (ns : ClassView.Section)
    (names : v.sections[v.names]? = some ns) (inside : ns.file.pos+ns.file.len ≤ src.size)
    (apart : Apart ns.file cut) (name : String) : v.section dst name = v.section src name := by
  unfold View.section
  simp only [names]
  rw [fr.window ns.file inside apart]

/-- Fresh ELF64 little-endian selection from protected header tables. -/
theorem Frame.freshView (fr : Frame src dst cut)
    (ident : src.extract 0 4 = Layout.magic) (cls : src[4]? = some 2)
    (ord : src[5]? = some 1) (ver : src[6]? = some 1) (sourceHeader : 64 ≤ src.size) :
    let f := Format.mk true false
    let h := f.field src f.header 0
    Apart ⟨0,f.header.size⟩ cut →
    (∀ i < h .phnum, Apart ⟨h .phoff+i*h .phentsize,f.program.size⟩ cut) →
    (∀ i < h .shnum, Apart ⟨h .shoff+i*h .shentsize,f.sectionTable.size⟩ cut) →
    view dst = view src := by
  intro f h eh ph sh
  have eh64 : 64 ≤ cut.pos ∨ cut.pos+cut.len ≤ 0 := eh
  have magic : dst.extract 0 4 = Layout.magic :=
    (fr.window ⟨0,4⟩ (by change 0+4 ≤ src.size; omega)
      (by change 0+4 ≤ cut.pos ∨ cut.pos+cut.len ≤ 0; omega)).trans ident

  have get (i : Nat) (small : i < 7) := fr.outside i (by
    unfold Apart at eh
    have : f.header.size = 64 := by decide
    dsimp only at eh
    omega)
  have hd := fr.field f f.header 0 eh
  have prog (i : Nat) (hi : i < h .phnum) := fr.field f f.program (h .phoff+i*h .phentsize) (ph i hi)
  have sec (i : Nat) (hi : i < h .shnum) := fr.field f f.sectionTable (h .shoff+i*h .shentsize) (sh i hi)
  have e1 : ((1 : UInt8) == 2) = false := by decide
  have e2 : ((2 : UInt8) == 1) = false := by decide
  have em : (Layout.magic == Layout.magic) = true := by decide
  unfold view
  simp only [magic,ident,get 4 (by decide),get 5 (by decide),get 6 (by decide),cls,ord,ver,
    beq_self_eq_true,Bool.and_self,ite_true,pure_bind,fr.size,e1,e2,em,Bool.false_or,Bool.true_or]
  dsimp only [f] at hd
  simp only [hd]
  split
  · split
    · split
      · have congrLoop {α β : Type} (n : Nat) (init : α)
            (a b : Nat → α → Except String (ForInStep α)) (k l : α → Except String β)
            (steps : ∀ i < n, ∀ acc, a i acc = b i acc) (rest : ∀ x, k x = l x) :
            (forIn [:n] init a >>= k) = (forIn [:n] init b >>= l) := by
          rw [range_congr n init a b steps,funext rest]
        apply congrLoop
        · intro i hi acc
          rw [prog i hi]
        · intro arr
          apply congrLoop
          · intro i hi acc
            rw [sec i hi]
          · intro arr
            rfl
      · simp only [bind, Except.bind]
    · simp only [bind, Except.bind]
  · simp only [bind, Except.bind]

abbrev coordinate (rows : Array (Nat × Nat)) (tag : Nat) : Except String Nat := do
  let ix ← uniqueIndex rows (fun (k,_) => k == tag) "runtime string-table coordinate"
  let some (_,value) := rows[ix]? | throw "missing tag"
  pure value

theorem Frame.runtimeStrings (fr : Frame src dst cut) (v : View) (di : Fin v.segments.size)
    (pht : Apart ⟨v.pht.pos,v.segments.size*v.format.program.size⟩ cut)
    (dyn pool : Span) (active : Array (Nat × Nat)) (address : Nat)
    (elected : uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC" = .ok di.val)
    (table : v.backing src (v.format.field src v.format.program (v.phBase di) .address)
      (v.format.field src v.format.program (v.phBase di) .fileSize) = .ok dyn)
    (origin : dyn.pos = v.format.field src v.format.program (v.phBase di) .offset)
    (rows : v.format.rows src dyn = .ok active) (clear : Apart dyn cut)
    (addr : coordinate active 5 = .ok address) (len : coordinate active 10 = .ok pool.len)
    (mapped : v.backing src address pool.len = .ok pool) :
    runtimeStrings v dst = refStrings (pool.bytes dst) active := by
  unfold ClassView.runtimeStrings
  simp only [elected,bind,Except.bind]
  rw [fr.programs v pht di,fr.backing v pht,table]
  simp only [←origin,beq_self_eq_true,need,ite_true]
  rw [fr.rows _ _ clear,rows]
  change (do
    let a ← coordinate active 5
    let n ← coordinate active 10
    let p ← v.backing dst a n
    refStrings (p.bytes dst) active) = _
  rw [addr,len]
  simp only [bind,Except.bind]
  rw [fr.backing v pht,mapped]

theorem Frame.dynamicStrings (fr : Frame src dst cut) (v : View) (dyn pool ns : ClassView.Section)
    (names : v.sections[v.names]? = some ns) (namesFit : ns.file.pos+ns.file.len ≤ src.size)
    (namesClear : Apart ns.file cut) (dynRead : v.section src ".dynamic" = .ok dyn)
    (poolRead : v.section src ".dynstr" = .ok pool) (dk : dyn.kind = 6) (pk : pool.kind = 3)
    (link : v.sections[dyn.link]? = some pool) (active : Array (Nat × Nat))
    (rows : v.format.rows src dyn.file = .ok active) (clear : Apart dyn.file cut) :
    v.dynamicStrings dst = refStrings (pool.file.bytes dst) active := by
  have lookup := fr.section v ns names namesFit namesClear
  have reflPool : (some pool == some pool) = true := by
    rcases pool with ⟨a,b,⟨c,d⟩,e,g⟩
    simp [BEq.beq,ClassView.instBEqSection.beq,ClassView.instBEqSpan.beq,Option.instBEq.beq]
  unfold View.dynamicStrings
  rw [lookup,dynRead]
  simp only [bind,Except.bind,dk,show ((6 : Nat) == 8) = false by decide,Bool.false_eq_true,if_false]
  rw [lookup,poolRead]
  simp only [pk,link,beq_self_eq_true,Bool.and_self,reflPool,ite_true]
  rw [fr.rows _ _ clear,rows]
  rfl

/-- Re-elect the actual VERDEF reader, retaining raw definitions and count;
only its final string-pool interpretation is recomputed. All elections below
are source observations, and all target reads follow from the byte frame. -/
theorem Frame.versionDefinitions (fr : Frame src dst cut) (v : View)
    (dyn pool defs ns : ClassView.Section) (di : Fin v.segments.size) (ds ix count : Nat)
    (active : Array (Nat × Nat)) (old : VersionDefinitions)
    (observed : v.versionDefinitions src = .ok old)
    (names : v.sections[v.names]? = some ns) (namesFit : ns.file.pos+ns.file.len ≤ src.size)
    (namesClear : Apart ns.file cut) (pht : Apart ⟨v.pht.pos,v.segments.size*v.format.program.size⟩ cut)
    (dynRead : v.section src ".dynamic" = .ok dyn) (poolRead : v.section src ".dynstr" = .ok pool)
    (poolIndex : uniqueIndex v.sections (· == pool) "dynamic string pool" = .ok ds)
    (defsIndex : uniqueIndex v.sections (·.kind == 0x6ffffffd) "GNU version-definition section" = .ok ix)
    (defsRead : v.sections[ix]? = some defs)
    (dynIndex : uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC" = .ok di.val)
    (dynamicBacking : v.backing src dyn.addr dyn.file.len = .ok dyn.file)
    (runtime : Span)
    (runtimeBacking : v.backing src (v.format.field src v.format.program (v.phBase di) .address)
      (v.format.field src v.format.program (v.phBase di) .fileSize) = .ok runtime)
    (runtimeSpan : runtime = ⟨v.format.field src v.format.program (v.phBase di) .offset,
      v.format.field src v.format.program (v.phBase di) .fileSize⟩)
    (runtimeRows : v.format.rows src runtime = .ok active) (runtimeClear : Apart runtime cut)
    (dynRows : v.format.rows src dyn.file = .ok active) (dynClear : Apart dyn.file cut)
    (countRead : versionDefinitionTagValue active 0x6ffffffd = .ok count)
    (addrRead : versionDefinitionTagValue active 5 = .ok pool.addr)
    (sizeRead : versionDefinitionTagValue active 10 = .ok pool.file.len)
    (poolBacking : v.backing src pool.addr pool.file.len = .ok pool.file)
    (defsAddr : versionDefinitionTagValue active 0x6ffffffc = .ok defs.addr)
    (defsBacking : v.backing src defs.addr defs.file.len = .ok defs.file)
    (shtClear : Apart ⟨v.shBase ix,v.format.sectionTable.size⟩ cut)
    (defsFit : defs.file.pos+defs.file.len ≤ src.size) (defsClear : Apart defs.file cut) :
    v.versionDefinitions dst = (do
      let names ← definitionNames v.format old.rows count ⟨pool.file.bytes dst⟩
      return ⟨old.index,old.rows,names⟩) := by
  have lookup := fr.section v ns names namesFit namesClear
  have fields := fr.programs v pht di
  have sht := fr.field v.format v.format.sectionTable (v.shBase ix) shtClear
  have raw := fr.window defs.file defsFit defsClear
  simp only [View.versionDefinitions,lookup,dynRead,poolRead,poolIndex,defsIndex,defsRead,dynIndex,
    fields,fr.backing v pht,dynamicBacking,←runtimeSpan,runtimeBacking,
    fr.rows _ _ runtimeClear,fr.rows _ _ dynClear,runtimeRows,dynRows,countRead,addrRead,sizeRead,
    poolBacking,defsAddr,defsBacking,sht,raw,bind,Except.bind,pure,Except.pure,need] at observed ⊢
  repeat' split at observed <;> simp_all
  cases observed
  rfl
end Patchelf.Research.VerdefPath
