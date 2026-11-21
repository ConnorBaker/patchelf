import Fragment
open Patchelf Elf ClassView
namespace ObjectBlocks
def collect (v : View) (src : ByteArray) (layers : List LoadPages) (s : Span) :
    Except String {m : Std.ExtHashMap Nat ByteArray // Normal (s.len,m)} := do
  let stop := s.pos+s.len
  need (stop ≤ 256^v.format.word) "object extent exceeds address space"
  if let some page := layers.reverse.find? fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s then
    if page.readable && page.zeroVA.pos ≤ s.pos && stop ≤ page.zeroVA.pos+page.zeroVA.len then
      return ⟨∅,empty_normal _⟩
  let cuts := (s.pos :: stop :: layers.flatMap (fun p =>
    [p.fileVA.pos,p.fileVA.pos+p.fileVA.len,p.zeroVA.pos,p.zeroVA.pos+p.zeroVA.len])).filter
    (fun x => s.pos ≤ x && x ≤ stop) |>.mergeSort
  let mut data : {m : Std.ExtHashMap Nat ByteArray // Normal (s.len,m)} := ⟨∅,empty_normal _⟩
  for hc : (a,b) in cuts.zip (cuts.drop 1) do
    if a == b then continue
    match initialByte layers a with
    | .missing => throw "inaccessible i386 relocation memory"
    | .zero => pure ()
    | .file off =>
      need (off+(b-a) ≤ Layout.roundUp src.size 4096) "i386 mapping extends past its backing file"
      let first := a-s.pos
      let stop := first+min (b-a) (src.size-off)
      for hk : k in [first/4096:(stop+4095)/4096] do
        let base := k*4096
        let lo := max first base
        let hi := min stop (base+4096)
        let part := src.extract (off+(lo-first)) (off+(hi-first))
        if hz : part.data.all (· == 0) then continue else
          have endpoints (x : Nat) (h : x ∈ cuts) : s.pos ≤ x ∧ x ≤ s.pos+s.len := by
            have q := (List.mem_filter.mp (List.mem_mergeSort.mp h)).2
            simpa using q
          have ha := endpoints a (List.of_mem_zip hc).1
          have hb := endpoints b (List.mem_of_mem_drop (List.of_mem_zip hc).2)
          have fits : lo-base + part.size ≤ width s.len k := by
            dsimp [part,lo,hi,first,stop,base,width] at *
            rw [ByteArray.size_extract]
            obtain ⟨low,high,_⟩ := hk
            change (a-s.pos)/4096 ≤ k at low
            omega
          let p : Payload := (s.len,data.val)
          data := ⟨(put p k (lo-base) part).2,
            put_normal data.property fits (Bool.eq_false_iff.mpr hz)⟩
  return data

/-- Every successful pair of executable collections can use the bytewise equality law directly. -/
theorem collected_eq {n m : Nat} (a : {x : Std.ExtHashMap Nat ByteArray // Normal (n,x)})
    (b : {x : Std.ExtHashMap Nat ByteArray // Normal (m,x)}) :
    (((n,a.val) : Payload) == (m,b.val)) = true ↔
      n = m ∧ ∀ i < n, value (n,a.val) i = value (m,b.val) i :=
  eq_iff _ _ a.property b.property
end ObjectBlocks
