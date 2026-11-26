import Editor.ResolutionErase
import Editor.ResolutionSearch

namespace RecordAppend

open Editor.Header Editor.ResolutionNote

def desc : ByteArray := ⟨#[102,111,111,0,61,47,112,47,102,111,111,0,0]⟩

theorem from_search : (Editor.ResolutionSearch.resolve (m := Id) (fun _ => false) (fun _ => true)
    [(1,"foo".toUTF8),(29,"/p".toUTF8)]).toOption = some desc := by decide +kernel

/-- A 24-byte GNU-owner record with eight opaque descriptor bytes. Its header,
    payload and extent have the same interpretation under alignments 4 and 8. -/
def foreignNote (f : Format) : ByteArray :=
  f.encode 4 4 ++ f.encode 8 4 ++ f.encode 3 4 ++ ⟨#[71,78,85,0,1,2,3,4,5,6,7,8]⟩

theorem small_alignments (f : Format) (b : ByteArray) (a : Nat) (h : a ≤ 4)
    (named : Bool) : scan f b a named = scan f b 4 named := by
  simp only [scan, Nat.max_eq_left h, Nat.max_self]

/-- Runtime emptiness by itself also accepts a trailing fragment at alignment 4. -/
theorem trailing (f : Format) :
    scan f ((foreignNote f).push 0) 4 = ([],24) ∧
    (scan f ((foreignNote f).push 0 ++ encode f desc) 4).1 = [] := by
  obtain ⟨w,b⟩ := f
  cases w <;> cases b <;> decide +kernel

/-- The named and runtime readers have different naming criteria and select
    the same descriptor on the canonical packet in all four ELF formats. -/
theorem four (f : Format) :
    scan f (foreignNote f) 4 = ([],24) ∧
    scan f (encode f desc) 4 true = ([desc],36) ∧
    scan f (foreignNote f ++ encode f desc) 4 = ([desc],60) ∧
    scan f (encode f desc ++ foreignNote f ++ encode f desc) 4 = ([desc,desc],96) := by
  obtain ⟨w,b⟩ := f
  cases w <;> cases b <;> decide +kernel

/-- The original is completely consumed under alignment 8, but the new
    canonical record has its descriptor at byte 20, where this reader needs 24. -/
theorem eight (f : Format) :
    scan f (foreignNote f) 8 = ([],24) ∧
    scan f (foreignNote f ++ encode f desc) 8 = ([],24) := by
  obtain ⟨w,b⟩ := f
  cases w <;> cases b <;> decide +kernel

/-- One complete record suffices for the named reader on any larger packet. -/
theorem named_first (f : Format) (b : ByteArray) (room : 12 ≤ b.size)
    (n d : Nat) (name : (f.read b 0 4).toOption.getD 0 = n)
    (len : (f.read b 4 4).toOption.getD 0 = d)
    (fits : aligned (12+n) 4 + d ≤ b.size) :
    (scan f b 4 true).1 = [b.extract (aligned (12+n) 4) (aligned (12+n) 4+d)] := by
  obtain ⟨m,hm⟩ : ∃ m, b.size/12 = m+1 := ⟨b.size/12-1,by omega⟩
  simp [scan,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,hm,List.range'_succ,
    List.forIn_cons,Nat.not_lt_of_ge room,name,len,Nat.not_lt_of_ge fits]

/-- Two copies of one descriptor that overlap must agree on the overlap. -/
theorem shared {b d : ByteArray} (base gap : Nat) (near : b.extract base (base+d.size) = d)
    (far : b.extract (base+gap) (base+gap+d.size) = d) (overlap : gap ≤ d.size) :
    d.extract gap d.size = d.extract 0 (d.size-gap) := by
  calc
    _ = (b.extract base (base+d.size)).extract gap d.size :=
      congrArg (·.extract gap d.size) near.symm
    _ = (b.extract (base+gap) (base+gap+d.size)).extract 0 (d.size-gap) := by
      simp only [ByteArray.extract_extract, Nat.add_zero, Nat.min_self]
      congr 1
      omega
    _ = _ := congrArg (·.extract 0 (d.size-gap)) far

/-- For a proposed displacement, compatible readings determine an actual byte
    string by appending exactly the unmatched suffix. -/
theorem compatible {d : ByteArray} (gap : Nat) (overlap : gap ≤ d.size) :
    (∃ b : ByteArray, b.extract 0 d.size = d ∧ b.extract gap (gap+d.size) = d) ↔
    d.extract gap d.size = d.extract 0 (d.size-gap) := by
  constructor
  · rintro ⟨b,near,far⟩
    exact shared 0 gap (by simpa using near) (by simpa using far) overlap
  · intro coincides
    refine ⟨d ++ d.extract (d.size-gap) d.size,by simp [ByteArray.extract_append],?_⟩
    rw [ByteArray.extract_append]
    have a : d.extract gap (gap+d.size) = d.extract gap d.size := by
      simpa using (ByteArray.extract_extract (a:=d) (i:=0) (j:=d.size) (k:=gap) (l:=gap+d.size))
    rw [a,coincides]
    have h : gap - d.size = 0 := by omega
    rw [h]
    simp [ByteArray.extract_extract,overlap]

/-- If the final pair of bytes occurs only at the end, sharing with another
    copy at positive displacement would put the same pair in the interior. -/
theorem single_terminator {b d : ByteArray} (p k : Nat) (gap : 0 < k) (room : k+2 ≤ d.size)
    (one : b.extract p (p+d.size) = d) (two : b.extract (p+k) (p+k+d.size) = d)
    (unique : ∀ i, i+2 < d.size → d.extract i (i+2) ≠ d.extract (d.size-2) d.size) : False := by
  have both := shared p k one two (by omega)
  have ends := congrArg (·.extract (d.size-k-2) (d.size-k)) both
  simp only [ByteArray.extract_extract, Nat.zero_add, Nat.min_self] at ends
  have h1 : k+(d.size-k-2) = d.size-2 := by omega
  have h2 : min (k+(d.size-k)) d.size = d.size := by omega
  have h3 : d.size-k-2+2 = d.size-k := by omega
  exact unique (d.size-k-2) (by omega) (by simpa [h1,h2,h3] using ends.symm)

/-- A four-byte shift precludes co-located named and 8-aligned descriptors
    for this actual filesystem search, for every possible backing byte string. -/
theorem unequal_roots (base : Nat) : ¬ ∃ b : ByteArray, b.extract base (base+desc.size) = desc ∧
    b.extract (base+4) (base+4+desc.size) = desc := by
  rintro ⟨b,one,two⟩
  exact (by decide +kernel : desc.extract 4 desc.size ≠ desc.extract 0 (desc.size-4))
    (shared base 4 one two (by decide +kernel))

end RecordAppend
