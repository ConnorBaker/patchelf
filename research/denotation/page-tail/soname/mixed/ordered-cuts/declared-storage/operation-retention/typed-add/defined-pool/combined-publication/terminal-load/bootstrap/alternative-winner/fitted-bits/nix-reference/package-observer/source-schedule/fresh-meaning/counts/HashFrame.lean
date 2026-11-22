import Patchelf.Elf.RuntimeNameCounts
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.MappedVersym
namespace HashFrame
abbrev Read := Nat → Nat → Except String ByteArray

theorem sysv_frame (f : Format) (r s : Read) (addr buckets limit : Nat)
    (heads : r (addr+8) (4*buckets) = s (addr+8) (4*buckets))
    (words : ∀ i < limit, r (addr+8+4*buckets+4*i) 4 = s (addr+8+4*buckets+4*i) 4) :
    sysvLookup f r addr buckets limit = sysvLookup f s addr buckets limit := by
  unfold sysvLookup
  rw [heads]
  congr 1
  funext h
  dsimp only
  congr 1
  congr 1
  funext i e
  dsimp only
  congr 1
  congr 1
  funext j e'
  dsimp only
  by_cases hi : e'.snd.snd.fst < limit
  · rw [words _ hi]
  · simp [need,hi,bind,Except.bind,pure,Except.pure]


private theorem loop_congr {xs : List α} {b : β} {f g : α → β → Except String (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ z, f x z = g x z) : forIn xs b f = forIn xs b g := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,h x (by simp)]
    cases g x b with
    | error _ => rfl
    | ok r =>
      cases r with
      | done => rfl
      | yield z => exact ih (fun u hu => h u (by simp [hu]))

private theorem range_congr (lo hi : Nat) {b : β} {f g : Nat → β → Except String (ForInStep β)}
    (h : ∀ i < hi, ∀ z, f i z = g i z) : forIn [lo:hi] b f = forIn [lo:hi] b g := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  apply loop_congr
  intro i mem
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp mem
  simp [Std.Legacy.Range.size] at hj ⊢
  apply h
  omega

theorem gnu_frame (f : Format) (r s : Read) (addr limit width : Nat) (header : ByteArray)
    (old : r addr 16 = .ok header) (hdr : s addr 16 = .ok header)
    (bloom : r (addr+16) (width*f.read header 8 4) = s (addr+16) (width*f.read header 8 4))
    (heads : let start := addr+16+width*f.read header 8 4;
      r start (4*f.read header 0 4) = s start (4*f.read header 0 4))
    (word : let chain := addr+16+width*f.read header 8 4 + 4*f.read header 0 4;
      ∀ i < limit, r (chain+4*(i-f.read header 4 4)) 4 = s (chain+4*(i-f.read header 4 4)) 4)
    (suffix : let chain := addr+16+width*f.read header 8 4 + 4*f.read header 0 4;
      ∀ lo i, i < limit → r (chain+4*(lo-f.read header 4 4)) (4*(i+1-lo))
       = s (chain+4*(lo-f.read header 4 4)) (4*(i+1-lo))) :
    gnuLookup f r addr limit width = gnuLookup f s addr limit width := by
  unfold gnuLookup
  rw [old,hdr]
  dsimp only [bind,Except.bind]
  rw [bloom,heads]
  let chain := addr+16+width*f.read header 8 4 + 4*f.read header 0 4
  let scan (read : Read) (last low : Nat) (bl hd : ByteArray) :=
    forIn (m := Except String) [last:limit] (⟨none,PUnit.unit⟩ : MProd (Option (Nat × Lookup)) PUnit)
      fun i _ => do
        let w ← read (chain+4*(i-f.read header 4 4)) 4
        if (f.read w 0 4).testBit 0 then
          let bytes ← read (chain+4*(low-f.read header 4 4)) (4*(i+1-low))
          return .done ⟨some (i+1,.gnu (f.read header 12 4) low bl hd bytes),PUnit.unit⟩
        return .yield ⟨none,PUnit.unit⟩
  have hscan (last low bl hd) : scan r last low bl hd = scan s last low bl hd := by
    apply range_congr
    intro i hi z
    dsimp only [chain]
    rw [word i hi,suffix low i hi]
  dsimp only [scan,chain,bind,Except.bind,pure,Except.pure] at hscan
  dsimp only [pure,Except.pure]
  simp only [hscan]


abbrev Rows := Array (Nat × Nat)
def unsupported (rows : Rows) :=
  rows.any fun r => ([17,18,19,0x6000000f,0x60000010,0x60000011,0x60000012] : List Nat).contains r.1
def selected (rows : Rows) (tag : Nat) :=
  dynamicValue rows tag "runtime symbol-count coordinate" "missing runtime symbol-count coordinate"
def relaProjection (collect : Bool) (fmt : Format) (_ : Nat) (t : RelocationTable) (_ : Array InitialWord) :=
  (t.role, if t.kind == 7 then relaNameUses64 fmt t.records t.role collect else (0,#[]))

theorem counts_congr (v : View) (src dst : ByteArray) (layers : List LoadPages) (old new : Rows)
    (size : src.size = dst.size)
    (machine : v.format.field src v.format.header 0 .machine = v.format.field dst v.format.header 0 .machine)
    (packed : unsupported old = unsupported new)
    (present : ∀ k ∈ [4,0x6ffffef5,23,0x6ffffff0], old.any (·.1 == k) = new.any (·.1 == k))
    (sel : ∀ k ∈ [4,0x6ffffef5,20], selected old k = selected new k)
    (sysv : ∀ a, selected old 4 = .ok a →
       let r := v.runtimeBytes (some layers) src
       let s := v.runtimeBytes (some layers) dst
       r a 8 = s a 8 ∧ ∀ h, r a 8 = .ok h →
         sysvExportCount v.format r a (v.format.read h 0 4) (src.size/v.format.symbol.size) =
         sysvExportCount v.format s a (v.format.read h 0 4) (src.size/v.format.symbol.size))
    (gnu : ∀ a, selected old 0x6ffffef5 = .ok a →
       gnuLookup v.format (v.runtimeBytes (some layers) src) a (src.size/v.format.symbol.size) v.format.word =
       gnuLookup v.format (v.runtimeBytes (some layers) dst) a (src.size/v.format.symbol.size) v.format.word)
    (rels : v.observeRelocationRows src (some layers) old (relaProjection (old.any (·.1 == 0x6ffffff0))) false =
            v.observeRelocationRows dst (some layers) new (relaProjection (old.any (·.1 == 0x6ffffff0))) false) :
    v.runtimeNameCounts64 src layers old = v.runtimeNameCounts64 dst layers new := by
  unfold View.runtimeNameCounts64
  dsimp only
  dsimp only [unsupported] at packed
  dsimp only [selected] at sel sysv gnu
  unfold relaProjection at rels
  rw [machine,←size,packed,←present 4 (by decide),←present 0x6ffffef5 (by decide),
    ←present 23 (by decide),←present 0x6ffffff0 (by decide),←sel 4 (by decide),←sel 0x6ffffef5 (by decide),←sel 20 (by decide),rels]
  cases gg : selected old 0x6ffffef5
  all_goals
    try have ge := gnu _ gg
    dsimp only [selected] at gg
    simp only [gg,bind,Except.bind] <;> try simp only [ge]
    cases ss : selected old 4 with
    | error _ => dsimp only [selected] at ss; simp only [ss]
    | ok a =>
      have sh := sysv a ss
      dsimp only [selected] at ss
      simp only [ss]
      rw [← sh.1]
      cases hh : v.runtimeBytes (some layers) src a 8 with
      | error _ => rfl
      | ok h => simp only; rw [sh.2 h hh]

#print axioms sysv_frame
#print axioms gnu_frame
#print axioms counts_congr
end HashFrame
