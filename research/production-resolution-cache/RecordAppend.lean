import Editor.ResolutionErase
import Editor.ResolutionSearch
import ElfTheory.Indirect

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

/-- The named reader takes its first descriptor exactly when it fits. -/
private theorem named_slice (f : Format) (b : ByteArray) (room : 12 ≤ b.size) (n d : Nat)
    (name : (f.read b 0 4).toOption.getD 0 = n) (len : (f.read b 4 4).toOption.getD 0 = d) :
    (scan f b 4 true).1 = if aligned (12+n) 4 + d ≤ b.size then
      [b.extract (aligned (12+n) 4) (aligned (12+n) 4+d)] else [] := by
  obtain ⟨m,hm⟩ : ∃ m, b.size/12 = m+1 := ⟨b.size/12-1,by omega⟩
  by_cases h : b.size < aligned (12+n) 4 + d <;>
    simp [scan,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,hm,List.range'_succ,
      List.forIn_cons,Nat.not_lt_of_ge room,name,len,h,← Nat.not_lt]

/-- One complete record suffices for the named reader on any larger packet. -/
theorem named_first (f : Format) (b : ByteArray) (room : 12 ≤ b.size)
    (n d : Nat) (name : (f.read b 0 4).toOption.getD 0 = n)
    (len : (f.read b 4 4).toOption.getD 0 = d)
    (fits : aligned (12+n) 4 + d ≤ b.size) :
    (scan f b 4 true).1 = [b.extract (aligned (12+n) 4) (aligned (12+n) 4+d)] := by
  simp [named_slice f b room n d name len,fits]

/-- Two overlapping or touching windows can be read from one packet exactly
    when they assign the same bytes to their intersection. -/
abbrev agree (left right : ByteArray) (gap : Nat) : Prop :=
  left.extract gap (gap + right.size) = right.extract 0 (left.size - gap)

theorem agree_of_reads {b left right : ByteArray} (base gap : Nat) (overlap : gap ≤ left.size)
    (near : b.extract base (base + left.size) = left)
    (far : b.extract (base + gap) (base + gap + right.size) = right) : agree left right gap := by
  unfold agree
  calc
    _ = (b.extract base (base + left.size)).extract gap (gap + right.size) :=
      congrArg (·.extract gap (gap + right.size)) near.symm
    _ = (b.extract (base + gap) (base + gap + right.size)).extract 0 (left.size-gap) := by
      simp only [ByteArray.extract_extract, Nat.add_zero]
      congr 1 <;> omega
    _ = _ := congrArg (·.extract 0 (left.size-gap)) far

/-- Append only the part of the second window absent from the first. -/
def join (left right : ByteArray) (gap : Nat) : ByteArray :=
  left ++ right.extract (left.size - gap) right.size

theorem join_reads {left right : ByteArray} {gap : Nat} (overlap : gap ≤ left.size)
    (h : agree left right gap) :
    (join left right gap).extract 0 left.size = left ∧
    (join left right gap).extract gap (gap + right.size) = right := by
  refine ⟨ByteArray.extract_append_eq_left rfl,?_⟩
  rw [join, ByteArray.extract_append, h, Nat.sub_eq_zero_of_le overlap, ByteArray.extract_extract]
  have endAt : min (left.size-gap + (gap+right.size-left.size)) right.size = right.size := by omega
  simp [endAt]

private theorem header_read_append (f : Format) (head tail : ByteArray) (pos : Nat)
    (fits : pos + 4 ≤ head.size) : f.read (head ++ tail) pos 4 = f.read head pos 4 := by
  have byte (i : Nat) (hi : i < 4) : (head ++ tail)[pos+i]! = head[pos+i]! := by
    rw [getElem!_pos (head ++ tail) (pos+i) (by simp; omega),getElem!_pos head (pos+i) (by omega),
      ByteArray.getElem_append_left (by omega)]
  have zero := byte 0 (by decide)
  simp only [Nat.add_zero] at zero
  have h₁ : ¬ head.size < pos + 4 := by omega
  have h₂ : ¬ head.size + tail.size < pos + 4 := by omega
  cases big : f.big <;>
    simp (disch := omega) [Format.read,word,big,ByteArray.size_append,Std.Legacy.Range.forIn_eq_forIn_range',
      List.range'_succ,pure,Except.pure,byte,zero,h₁,h₂]

/-- A qualified original note header selects the descriptor. A bounded string
    table may select a spelling that starts in that descriptor and ends after it.
    The head, the pool bounds and the index are fixed before constructing bytes. -/
theorem named_spelling {f : Format} {head payload name : ByteArray} {n gap pos len i : Nat}
    (room : 12 ≤ head.size) (nameLen : (f.read head 0 4).toOption.getD 0 = n)
    (descLen : (f.read head 4 4).toOption.getD 0 = payload.size)
    (start : aligned (12+n) 4 = head.size) (overlap : gap ≤ payload.size)
    (site : pos+i = head.size+gap) :
    (∃ tail : ByteArray, (scan f (head ++ tail) 4 true).1 = [payload] ∧
      ElfTheory.Indirect.spelling ((head ++ tail).extract pos (pos+len)) i = some name) ↔
      i+name.size < len ∧ 0 ∉ name.data ∧ agree payload (name.push 0) gap := by
  have selects (tail : ByteArray) : (scan f (head ++ tail) 4 true).1 =
      if payload.size ≤ tail.size then [tail.extract 0 payload.size] else [] := by
    rw [named_slice f _ (by simp; omega) n payload.size
      (by rwa [header_read_append _ _ _ _ (by omega)]) (by rwa [header_read_append _ _ _ _ (by omega)]),
      start,ByteArray.size_append]
    simp [← ByteArray.extract_append_size_add (a:=head) (b:=tail) (i:=0) (j:=payload.size)]
  have spelling (tail : ByteArray) :
      ElfTheory.Indirect.spelling ((head ++ tail).extract pos (pos+len)) i = some name ↔
      i+name.size < len ∧ 0 ∉ name.data ∧ tail.extract gap (gap+(name.push 0).size) = name.push 0 := by
    rw [ElfTheory.Indirect.spelling_extract_iff,Editor.StringPool.lookup_iff_wire,site,Nat.add_assoc,
      ByteArray.extract_append_size_add]
    simp [and_comm]
  constructor
  · rintro ⟨tail,note,text⟩
    rw [selects] at note
    split at note <;> try contradiction
    simp only [List.cons.injEq] at note
    obtain ⟨bound,clean,far⟩ := (spelling _).mp text
    exact ⟨bound,clean,agree_of_reads 0 gap overlap (by simpa using note.1) (by simpa using far)⟩
  · rintro ⟨bound,clean,h⟩
    have ⟨near,far⟩ := join_reads overlap h
    have fits : payload.size ≤ (join payload (name.push 0) gap).size := by simp [join]
    exact ⟨_,by simp [selects,fits,near],(spelling _).mpr ⟨bound,clean,far⟩⟩

/-- One spelling crosses the descriptor boundary. Removing its NUL from the
    pool leaves the note unchanged and makes the ordinary spelling reader fail.
    The same retained descriptor rules out a conflicting first letter. -/
theorem crossing (f : Format) :
    let head := (encode f "lib".toUTF8).extract 0 20
    let packet := head ++ join "lib".toUTF8 ("ibx".toUTF8.push 0) 1
    (scan f packet 4 true).1 = ["lib".toUTF8] ∧
      ElfTheory.Indirect.spelling (packet.extract 20 25) 1 = some "ibx".toUTF8 ∧
      ElfTheory.Indirect.spelling (packet.extract 20 24) 1 = none ∧
      ¬ agree "lib".toUTF8 ("abx".toUTF8.push 0) 1 := by
  obtain ⟨w,b⟩ := f
  cases w <;> cases b <;> decide +kernel

/-- The two parsers discard owner padding that an opaque carrier retains. -/
theorem padding (f : Format) :
    let record := encode f ⟨#[65,0,0]⟩
    let other := record.set! 18 1
    record ≠ other ∧ scan f record 4 true = scan f other 4 true ∧
      scan f record 4 false = scan f other 4 false := by
  obtain ⟨w,b⟩ := f
  cases w <;> cases b <;> decide +kernel

private theorem agree_self (d : ByteArray) (gap : Nat) :
    agree d d gap ↔ d.extract gap d.size = d.extract 0 (d.size-gap) := by
  have clamp : d.extract gap (gap+d.size) = d.extract gap d.size := by
    simpa using (ByteArray.extract_extract (a:=d) (i:=0) (j:=d.size) (k:=gap) (l:=gap+d.size))
  simp [agree,clamp]

/-- Two copies of one descriptor that overlap must agree on the overlap. -/
theorem shared {b d : ByteArray} (base gap : Nat) (near : b.extract base (base+d.size) = d)
    (far : b.extract (base+gap) (base+gap+d.size) = d) (overlap : gap ≤ d.size) :
    d.extract gap d.size = d.extract 0 (d.size-gap) := by
  simpa only [agree_self] using agree_of_reads base gap overlap near far

/-- For a proposed displacement, compatible readings determine an actual byte
    string by appending exactly the unmatched suffix. -/
theorem compatible {d : ByteArray} (gap : Nat) (overlap : gap ≤ d.size) :
    (∃ b : ByteArray, b.extract 0 d.size = d ∧ b.extract gap (gap+d.size) = d) ↔
    d.extract gap d.size = d.extract 0 (d.size-gap) := by
  constructor
  · rintro ⟨b,near,far⟩
    exact shared 0 gap (by simpa using near) (by simpa using far) overlap
  · intro coincides
    exact ⟨_,join_reads overlap ((agree_self d gap).mpr coincides)⟩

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
