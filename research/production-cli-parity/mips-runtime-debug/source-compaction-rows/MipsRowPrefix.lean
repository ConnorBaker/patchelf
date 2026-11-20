import MipsRowScan
import MipsRowField
namespace Patchelf.Elf.ClassView.CompactProof
open StoredNeeded

abbrev DynRow := Nat × Nat

def placedRow (f : Format) (row : DynRow) (old new : Nat) : DynRow :=
  if new != old && row.1 == 0x70000035 then
    (row.1,(row.2+(old-new)*f.dynamic.size)%256^f.word)
  else row

def wantedRows (f : Format) (old : Array DynRow) (keep : DynRow → Bool) : Array DynRow :=
  old.zipIdx.foldl (fun out (row,i) =>
    if keep row then out.push (placedRow f row i out.size) else out) #[]

theorem relative_preserved (f : Format) (base old new value : Nat) (le : new ≤ old) :
    (base+new*f.dynamic.size+(placedRow f (0x70000035,value) old new).2)%256^f.word =
      (base+old*f.dynamic.size+value)%256^f.word := by
  by_cases h : new = old
  · simp [placedRow,h]
  · have sum : new*f.dynamic.size+(old-new)*f.dynamic.size = old*f.dynamic.size := by
      rw [← Nat.add_mul];congr 1;omega
    simp only [placedRow,bne_iff_ne.mpr h,beq_self_eq_true,Bool.and_self,ite_true]
    rw [Nat.add_mod_mod]
    congr 1
    omega

def recordSpan (f : Format) (s : Span) (i : Nat) : Span :=
  ⟨s.pos+i*f.dynamic.size,f.dynamic.size⟩

private def validates (f : Format) (bytes : ByteArray) (want : Option DynRow) : Bool :=
  match want with
  | none => f.field bytes f.dynamic 0 .tag == 0
  | some (t,v) => t != 0 && f.field bytes f.dynamic 0 .tag == t && f.field bytes f.dynamic 0 .value == v

structure AssignedRow (ws : Words) (f : Format) (s : Span) (want : Option DynRow) : Prop where
  localRead : ∃ bytes, (s,bytes) ∈ ws ∧ bytes.size=f.dynamic.size ∧ validates f bytes want

private def assigned? (ws : Words) (f : Format) (s : Span) (want : Option DynRow) :
    Option (PLift (AssignedRow ws f s want)) :=
  ws.attach.findSome? fun ⟨(q,bytes),mem⟩ =>
    if pos : q.pos=s.pos then
      if len : q.len=s.len then
        if size : bytes.size=f.dynamic.size then
          if ok : validates f bytes want then
            have e : q=s := by cases q;cases s;congr
            some ⟨⟨⟨_,e ▸ mem,size,ok⟩⟩⟩
          else none
        else none
      else none
    else none

structure RowPrefix (src : ByteArray) (ws : Words) (f : Format) (span : Span) (wanted : Array DynRow) : Prop where
  inside : span.within src.size
  whole : span.len % f.dynamic.size = 0
  room : wanted.size < span.len/f.dynamic.size
  active : ∀ i : Fin wanted.size, AssignedRow ws f (recordSpan f span i) (some wanted[i])
  stop : AssignedRow ws f (recordSpan f span wanted.size) none

def qualify (src : ByteArray) (ws : Words) (f : Format) (span : Span) (wanted : Array DynRow) :
    Except String (PLift (RowPrefix src ws f span wanted)) := do
  if inside : span.within src.size then
    if whole : span.len % f.dynamic.size = 0 then
      if room : wanted.size < span.len/f.dynamic.size then
        if active : ∀ i : Fin wanted.size, (assigned? ws f (recordSpan f span i) (some wanted[i])).isSome then
          if let some stop := assigned? ws f (recordSpan f span wanted.size) none then
            return ⟨⟨inside,whole,room,fun i => ((assigned? ws f (recordSpan f span i) (some wanted[i])).get (active i)).down,stop.down⟩⟩
  throw "source word schedule does not cover the compacted row prefix"

theorem RowPrefix.read (p : RowPrefix src ws f span wanted) (license : Licensed src ws frame) :
    f.rows (emit src ws) span = .ok wanted := by
  apply decode_rows _ _ _ _ (by simpa using p.inside) p.whole p.room
  · intro i
    obtain ⟨bytes,member,size,ok⟩ := (p.active i).localRead
    have eqs := fun slot => field_local f (emit src ws) bytes f.dynamic _ slot (emit_word license member) size
    simpa only [validates,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,← eqs, and_assoc] using ok
  · obtain ⟨bytes,member,size,ok⟩ := p.stop.localRead
    rw [field_local f (emit src ws) bytes f.dynamic _ .tag (emit_word license member) size]
    simpa [validates] using ok

end Patchelf.Elf.ClassView.CompactProof
