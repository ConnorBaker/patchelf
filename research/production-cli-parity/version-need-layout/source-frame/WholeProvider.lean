import ProviderEdit
import NeedWalk
namespace Patchelf.Research.NeedStable
open Elf Elf.Decode Elf.Reader Elf.Writer

private theorem chain_acc (get : Nat → α) (next : α → UInt32) (p n : Nat) (acc : Array α) :
    decodeChainLoop get next p n acc = acc ++ decodeChain get next p n := by
  induction n generalizing acc p with
  | zero => simp [decodeChain,decodeChainLoop]
  | succ n ih =>
    unfold decodeChain
    simp only [decodeChainLoop]
    split
    · simp
    · rw [ih _ (acc.push _),ih _ (#[].push _)]
      simp

private theorem chain_cons (get : Nat → α) (next : α → UInt32) (p n : Nat) :
    decodeChain get next p (n+1) = #[get p] ++
      (if next (get p) = 0 then #[] else decodeChain get next (p+(next (get p)).toNat) n) := by
  unfold decodeChain
  rw [decodeChainLoop]; split
  · simp
  · exact chain_acc .. 

private theorem no_steps {get : Nat → α} {next : α → UInt32}
    (h : decodeChain get next p n = #[]) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [chain_cons] at h
    have sz := congrArg Array.size h
    simp at sz

private theorem same_tail (o n : Nat → α) (next : α → UInt32)
    (agree : ∀ i, 8 ≤ i → n i = o i) (p fuel : Nat) (hp : 8 ≤ p) :
    decodeChain n next p fuel = decodeChain o next p fuel := by
  simpa using decodeChain_mapOn (old := o) (new := n) (oldNext := next) (newNext := next)
    id id (fun _ i => 8 ≤ i) (fuel := fuel) hp (fun _ i hi => agree i hi)
    (fun _ _ _ => rfl) (fun _ _ h _ => ⟨by dsimp at *; omega,rfl⟩)

private theorem byte_at (s : ByteArray) (f : UInt32) (fit : 16 ≤ s.size)
    (i : Nat) (out : i < 4 ∨ 8 ≤ i) : readU8 (providerBytes s f) i = readU8 s i := by
  have four : (s.extract 0 4).size = 4 := by simp [ByteArray.size_extract]; omega
  have eight : (s.extract 0 4 ++ writeU32 f).size = 8 := by simp [four,ByteArray.size_append]
  have tail : (s.extract 8 s.size).size = s.size-8 := by simp [ByteArray.size_extract]
  have size : (providerBytes s f).size = s.size := by simp only [providerBytes,ByteArray.size_append,four,writeU32_size,tail]; omega
  by_cases live : i < s.size
  · rw [readU8_eq_getElem _ _ (by omega),readU8_eq_getElem _ _ live]
    rcases out with lo|hi
    · simp only [providerBytes,ByteArray.getElem_append_left (show i < (s.extract 0 4 ++ writeU32 f).size by omega),
        ByteArray.getElem_append_left (show i < (s.extract 0 4).size by omega),
        ByteArray.getElem_extract,Nat.zero_add]
    · rw [ByteArray.getElem_append_right (hle := show (s.extract 0 4 ++ writeU32 f).size ≤ i by omega)]
      simp only [ByteArray.getElem_extract,eight]
      congr 1; omega
  · simp [readU8,size,live]

private theorem aux_kept (s : ByteArray) (f : UInt32) (fit : 16 ≤ s.size) (p n : Nat) (hp : 8 ≤ p) :
    decodeVernauxChain (providerBytes s f) p n = decodeVernauxChain s p n := by
  apply same_tail _ _ _ _ _ _ hp
  intro i hi
  simp (disch := exact Or.inr (by omega)) only [decodeVernaux,readU16,readU32,byte_at s f fit]

private theorem header_kept (s : ByteArray) (f : UInt32) (fit : 16 ≤ s.size) (i : Nat) (hi : 8 ≤ i) :
    decodeVerneed (providerBytes s f) i = decodeVerneed s i := by
  simp (disch := exact Or.inr (by omega)) only [decodeVerneed,Layout.VerneedField.byteOffset,readU16,readU32,byte_at s f fit]
  rw [aux_kept s f fit _ _ (by omega)]

private theorem aux_zero (s : ByteArray) (p : Nat) : decodeVernauxChain s p 0 = #[] := rfl

private theorem head_read (s : ByteArray) (f : UInt32) (fit : 16 ≤ s.size)
    (ha : 8 ≤ (decodeVerneed s 0).vn_aux.toNat ∨ (decodeVerneed s 0).aux = #[]) :
    decodeVerneed (providerBytes s f) 0 = {decodeVerneed s 0 with vn_file := f} := by
  have file : readU32 (providerBytes s f) 4 = f := provider_readback s f (by omega)
  have first16 (p : Nat) (h : p+2 ≤ 4) : readU16 (providerBytes s f) p = readU16 s p := by
    simp (disch := exact Or.inl (by omega)) only [readU16,byte_at s f fit]
  have last32 (p : Nat) (h : 8 ≤ p) : readU32 (providerBytes s f) p = readU32 s p := by
    simp (disch := exact Or.inr (by omega)) only [readU32,byte_at s f fit]
  simp only [decodeVerneed,Layout.VerneedField.byteOffset,Nat.zero_add,file,first16 0 (by decide),
    first16 2 (by decide),last32 8 (by decide),last32 12 (by decide),Verneed.mk.injEq,
    true_and]
  rcases ha with good|none
  · exact aux_kept s f fit _ _ good
  · simp only [decodeVerneed,Layout.VerneedField.byteOffset,Nat.zero_add] at none
    have zero := no_steps (get := decodeVernaux s) (next := (·.vna_next)) (p := (readU32 s 8).toNat)
      (n := (readU16 s 2).toNat) none
    simp only [zero,aux_zero]

theorem provider_chain (s : ByteArray) (f : UInt32) (fuel : Nat) (rest : Array Verneed)
    (fit : Bounded s (decodeVerneedChain s 0 fuel))
    (rows : decodeVerneedChain s 0 fuel = #[decodeVerneed s 0] ++ rest)
    (ha : 8 ≤ (decodeVerneed s 0).vn_aux.toNat ∨ (decodeVerneed s 0).aux = #[])
    (hn : 8 ≤ (decodeVerneed s 0).vn_next.toNat ∨ rest = #[]) :
    decodeVerneedChain (providerBytes s f) 0 fuel = #[{decodeVerneed s 0 with vn_file := f}] ++ rest := by
  rw [rows] at fit
  simp only [Bounded,Array.toList_append,List.singleton_append] at fit
  have bounded : 16 ≤ s.size := fit.1.1
  have first := head_read s f bounded ha
  cases fuel with
  | zero =>
    have sz := congrArg Array.size rows
    simp [decodeVerneedChain,decodeChain,decodeChainLoop] at sz
    omega
  | succ n =>
    simp only [decodeVerneedChain,chain_cons,first] at rows ⊢
    by_cases stop : (decodeVerneed s 0).vn_next = 0
    · simp only [stop,if_true] at rows ⊢
      have sz := congrArg Array.size rows
      have empty : rest = #[] := Array.eq_empty_of_size_eq_zero (by simpa using sz)
      rw [empty]
    · simp only [stop,if_false,Nat.zero_add] at rows ⊢
      have tail := congrArg (fun a : Array Verneed => a.toList.drop 1) rows
      simp only [Array.toList_append,List.singleton_append,List.drop_succ_cons,List.drop_zero] at tail
      have source := Array.toList_inj.mp tail
      rcases hn with later | empty
      · rw [same_tail _ _ _ (header_kept s f bounded) _ _ later,source]
      · have zero := no_steps (source.trans empty)
        subst n
        rw [empty]
        rfl

theorem rewrite_provider_chain (src : ByteArray) (ds : StringSection) (old : String) (newFile : UInt32)
    (fuel : Nat) (rest : Array Verneed)
    (fit : Bounded src (decodeVerneedChain src 0 fuel))
    (rows : decodeVerneedChain src 0 fuel = #[decodeVerneed src 0] ++ rest)
    (inside : (decodeVerneed src 0).vn_file.toNat < ds.size)
    (hit : ds.lookup ⟨_,inside⟩ = some old.toUTF8)
    (others : ∀ a ∈ rest, ∀ h : a.vn_file.toNat < ds.size, ds.lookup ⟨_,h⟩ ≠ some old.toUTF8)
    (ha : 8 ≤ (decodeVerneed src 0).vn_aux.toNat ∨ (decodeVerneed src 0).aux = #[])
    (hn : 8 ≤ (decodeVerneed src 0).vn_next.toNat ∨ rest = #[]) :
    decodeVerneedChain (Adapter.writeVerneedInto
      ((VerneedSection.mk (decodeVerneedChain src 0 fuel)).rewriteVnFile ds old newFile) src) 0 fuel =
      #[{decodeVerneed src 0 with vn_file := newFile}] ++ rest := by
  rw [rewrite_provider_bytes src ds old newFile fuel rest fit rows inside hit others ha hn]
  exact provider_chain _ _ _ _ fit rows ha hn

end Patchelf.Research.NeedStable
#print axioms Patchelf.Research.NeedStable.rewrite_provider_chain
#print axioms Patchelf.Research.NeedStable.provider_chain
