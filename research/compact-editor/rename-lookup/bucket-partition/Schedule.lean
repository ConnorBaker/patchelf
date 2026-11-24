import EmptyGNU
open Editor
open private Previous.gnuTable Previous.words Previous.heads? from Previous
open private Editor.SymbolHash.words Editor.SymbolHash.gnuTable Editor.SymbolHash.partition Editor.SymbolHash.heads from Editor.SymbolHash
namespace Bounds
private theorem ret (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
/-- Compare only bucket choices visited by the stored capacity, independently of bloom words, links or encoding. -/
def schedule (hs : Array Nat) (first : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | k, fuel+1 =>
    let g := Editor.SymbolHash.partition k (fun i => hs[i-first]!) (Array.range' first hs.size)
    let old := Previous.heads? hs first k
    if g.all (fun a => a.isEmpty || a.back!+1 == a[0]!+a.size) then old == some (Editor.SymbolHash.heads g)
    else old.isNone && schedule hs first (k/2) fuel

theorem gnuSchedule (f : Header.Format) (b : ByteArray) (ns : Array ByteArray) (k first n shift : Nat) (stored : Array Nat)
    (a : f.read b 0 4 = .ok k) (a' : f.read b 4 4 = .ok first) (a'' : f.read b 8 4 = .ok n)
    (v : f.read b 12 4 = .ok shift)
    (shape : (k > 0 && n > 0 && n &&& (n-1) == 0 && shift < 32 && 16+f.width*n+4*k ≤ b.size) = true)
    (get : Previous.words f b (16+f.width*n) 4 k = .ok stored) (nonempty : stored.all (· == 0) = false)
    (suffix : (first > 0 && first < ns.size && ns.size < 2^32 &&
               16+f.width*n+4*(k+ns.size-first) ≤ b.size) = true)
    (hs : Array Nat) (hashes : (ns.extract first ns.size).map SymbolHash.gnuHash = hs) :
    schedule hs first k (k.log2+1) = true → Previous.gnuTable f b ns = Editor.SymbolHash.gnuTable f b ns := by
  intro permitted
  have get' : Editor.SymbolHash.words f b (16+f.width*n) 4 k = .ok stored := get
  have hashes' : (ns.extract first ns.size).map Previous.gnuHash = hs := hashes
  simp only [Previous.gnuTable,Editor.SymbolHash.gnuTable,a,a',a'',v,ret,shape,↓reduceIte,
    get,get',nonempty,Bool.false_eq_true, suffix,hashes,hashes']
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  generalize hx : List.range' 0 (k.log2+1) = xs
  have valid : schedule hs first k xs.length = true := by simpa [←hx] using permitted
  clear hx permitted
  generalize he : ((none : Option (ByteArray × Option Nat)), k) = st
  have elig : schedule hs first st.2 xs.length = true := by simpa [←he] using valid
  clear he valid
  induction xs generalizing st with
  | nil => rfl
  | cons i tail ih =>
    rcases st with ⟨s,j⟩
    let g := Editor.SymbolHash.partition j (fun i => hs[i-first]!) (Array.range' first hs.size)
    by_cases chosen : g.all (fun a => a.isEmpty || a.back!+1 == a[0]!+a.size) = true
    · have h : Previous.heads? hs first j = some (Editor.SymbolHash.heads g) := by
        simpa [schedule,g,chosen] using elig
      dsimp only [g] at chosen h
      simp only [List.forIn_cons,h,chosen,↓reduceIte,bind_assoc,List.forIn_pure_yield_eq_foldl,bind_pure_comp]
      rfl
    · have info : (Previous.heads? hs first j).isNone = true ∧ schedule hs first (j/2) tail.length = true := by
        simpa [schedule,g,chosen] using elig
      have old := Option.isNone_iff_eq_none.mp info.1
      dsimp only [g] at chosen
      simp only [List.forIn_cons,old,chosen,pure_bind]
      exact ih _ info.2
end Bounds
