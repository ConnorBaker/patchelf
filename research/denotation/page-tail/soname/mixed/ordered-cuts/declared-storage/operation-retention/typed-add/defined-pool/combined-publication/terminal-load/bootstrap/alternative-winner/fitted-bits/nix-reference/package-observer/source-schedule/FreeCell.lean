import Joined
open Patchelf Elf ClassView StoredNeeded CLI
namespace SourceWindow

def cell (i : Nat) (b : UInt8) : Span × ByteArray := (⟨i,1⟩,⟨#[b]⟩)

private theorem byteAt (ws : Words) (i j : Nat) (b : UInt8) :
    assigned (cell i b::ws) j = if i=j then some b else assigned ws j := by
  unfold assigned
  rw [List.findSome?_cons]
  by_cases eq : i=j
  · subst j
    simp only [cell,Nat.le_refl,if_true,Nat.sub_self]; rfl
  · by_cases lo : i≤j
    · have far : ¬ j-i < 1 := by omega
      have absent : (⟨#[b]⟩ : ByteArray)[j-i]? = none := getElem?_neg _ _ far
      simp only [cell,if_pos lo,absent,if_neg eq]
    · simp [cell,eq,lo]

/-- The original can license an arbitrary byte at a disjoint, in-bounds cell. -/
theorem freeCell (base : Licensed src ws reads) (fit : i<src.size)
    (words : ∀ w ∈ ws, ∀ j : Fin w.2.size, w.1.pos+j≠i)
    (outside : ∀ s ∈ reads, ¬(s.pos≤i ∧ i<s.pos+s.len)) (b : UInt8) :
    Licensed src (cell i b::ws) reads := by
  constructor
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · refine ⟨by simp [cell]; omega,rfl,?_⟩
      intro j
      have hj : j.val=0 := by have hj : j.val < 1 := j.isLt; omega
      change assigned (cell i b::ws) (i+j) = some ((⟨#[b]⟩ : ByteArray)[j.val]'(j.isLt))
      rw [byteAt]
      simp only [hj,Nat.add_zero,if_true]
      rfl
    · obtain ⟨bound,size,ok⟩ := base.1 w hw
      exact ⟨bound,size,fun j => by rw [byteAt,if_neg (Ne.symm (words w hw j))]; exact ok j⟩
  · intro s hs
    refine ⟨(base.2 s hs).1,?_⟩
    intro w hw j lo hi
    rcases List.mem_cons.mp hw with rfl|hw
    · have hj : j.val=0 := by have hj : j.val < 1 := j.isLt; omega
      exact False.elim (outside s hs ⟨by simpa [cell,hj] using lo,by simpa [cell,hj] using hi⟩)
    · exact (base.2 s hs).2 w hw j lo hi

private theorem onlyTemplate (base : Licensed src ws reads) (fit : i < src.size) (b : UInt8)
    (good : Licensed src (cell i b::ws) reads)
    (locked : (∃ w ∈ ws, ∃ j : Fin w.2.size, w.1.pos+j=i) ∨
      ∃ s ∈ reads, s.pos≤i ∧ i<s.pos+s.len) :
    b = (emit src ws)[i]'(by simpa using fit) := by
  rcases locked with ⟨⟨s,bs⟩,hw,j,at_⟩ | ⟨s,hs,lo,hi⟩
  · obtain ⟨_,len,_⟩ := base.1 (s,bs) hw
    obtain ⟨_,_,codes⟩ := good.1 (s,bs) (List.mem_cons_of_mem _ hw)
    have hc := codes j
    change assigned (cell i b::ws) (s.pos+j) = some bs[j.val] at hc
    change s.pos+j=i at at_
    rw [at_,byteAt,if_pos rfl] at hc
    have h := congrArg (fun v : ByteArray => v[j.val]?) (emit_word base hw)
    change ((emit src ws).extract s.pos (s.pos+s.len))[j.val]? = bs[j.val]? at h
    have width : j.val < s.len := by change s.len=bs.size at len; rw [len]; exact j.isLt
    rw [DormantFrame.extract_at _ _ _ _ (by omega),at_,getElem?_pos (emit src ws) i (by simpa using fit),getElem?_pos bs j.val j.isLt] at h
    exact (Option.some.inj hc).trans (Option.some.inj h).symm
  · have fromSource := (good.2 s hs).2 (cell i b) (List.mem_cons_self)
      (⟨0,by decide⟩ : Fin 1) (by simpa [cell] using lo) (by simpa [cell] using hi)
    change src[i+0]? = some b at fromSource
    have h := congrArg (fun v : ByteArray => v[i-s.pos]?) (emit_read base hs)
    change ((emit src ws).extract s.pos (s.pos+s.len))[i-s.pos]? = (src.extract s.pos (s.pos+s.len))[i-s.pos]? at h
    rw [DormantFrame.extract_at _ _ _ _ (by omega),DormantFrame.extract_at _ _ _ _ (by omega),
      Nat.add_sub_of_le lo,getElem?_pos (emit src ws) i (by simpa using fit)] at h
    exact Option.some.inj (fromSource.symm.trans h.symm)

private theorem preferWitness (file key : ByteArray) (i : Fin file.size) (old mask b : UInt8)
    (same : b=file[i]) (bits : b &&& mask=old &&& mask)
    (absent : ¬ key.data.toList <:+: (file.set i b).data.toList) :
    preferred file key i old mask = some b := by
  subst b
  have no : FileByte.contains (file.set i file[i]).data key.data = false := by
    simpa only [← FileByte.infix_iff,Bool.not_eq_true] using absent
  unfold preferred
  apply if_pos
  rw [Bool.and_eq_true]
  exact ⟨beq_iff_eq.mpr bits,by simpa only [FileByte.exactRestrictions,Bool.not_eq_true'] using no⟩

theorem preferred_licensed (src key : ByteArray) (ws : Words) (uses : List Span)
    (i : Fin src.size) (mask : UInt8) (baseRights : Licensed src ws uses) :
    let file := emit src ws
    let j : Fin file.size := ⟨i.val,by simpa only [file,emit_size] using i.isLt⟩
    (∃ b, b &&& mask = src[i] &&& mask ∧ ¬ key.data.toList <:+: (file.set j b).data.toList ∧
      Licensed src (cell i b::ws) uses) →
    ∃ b, preferred file key j src[i] mask = some b ∧ Licensed src (cell i b::ws) uses := by
  intro file j ⟨b,bits,absent,compatible⟩
  classical
  by_cases locked : (∃ w ∈ ws, ∃ k : Fin w.2.size, w.1.pos+k=i) ∨
      (∃ s ∈ uses, s.pos≤i ∧ i<s.pos+s.len)
  · have same := onlyTemplate baseRights i.isLt b compatible locked
    exact ⟨b,preferWitness file key j _ mask b same bits absent,compatible⟩
  · have someByte := (FileByte.feasible file key j _ mask).mpr ⟨b,bits,absent⟩
    rw [← preferredDomain] at someByte
    obtain ⟨value,found⟩ := Option.isSome_iff_exists.mp someByte
    exact ⟨value,found,freeCell baseRights i.isLt
      (fun w hw k e => locked (.inl ⟨w,hw,k,e⟩)) (fun s hs h => locked (.inr ⟨s,hs,h⟩)) value⟩

theorem baseFromSource (original : Licensed src ws old) (witness : Licensed src (cell i b::ws) uses) :
    Licensed src ws uses := by
  refine ⟨original.1, fun s hs => ⟨(witness.2 s hs).1,?_⟩⟩
  intro w hw
  exact (witness.2 s hs).2 w (List.mem_cons_of_mem _ hw)

theorem feasible_observers {src text key : ByteArray} {va base : Nat} {mask : UInt8}
    (r : Backed src va base) (above : va ≥ 31)
    (rolesRead : pathNameSource src = .ok (some roles))
    (plan : MappedPathSet.prepare src roles 29 true text.isEmpty = .ok p)
    (resources : PathIndex.Resources p.format src text p.sites (fun _ => true) picked p.fixed p.reads) :
    let ws := PathIndex.words p.format picked ++ p.fixed
    let file := emit src ws
    let i : Fin file.size := ⟨base+31,by simp [file]; have := r.bounds; omega⟩
    let uses := DormantFrame.footprint src r.v.format ++ programReads r.v ++ [⟨base,31⟩,⟨base+32,31⟩]
    (∃ b, b &&& mask = (src[base+31]'(by have := r.bounds; omega)) &&& mask ∧
      ¬ key.data.toList <:+: (file.set i b).data.toList ∧ Licensed src (cell i b::ws) uses) →
    ∃ out, proposal src text key va mask = .ok (some out) ∧
      checkFileContext {consumers := observers va mask key} src out = .ok () := by
  intro ws file i uses feasible
  obtain ⟨witness,bits,clear,ok⟩ := feasible
  have baseRights := baseFromSource resources.2 ok
  let pos : Fin src.size := ⟨base+31,by have := r.bounds; omega⟩
  obtain ⟨b,found,licensed⟩ := preferred_licensed src key ws uses pos mask baseRights ⟨witness,bits,clear,ok⟩
  refine ⟨file.set i.1 b i.2,?_⟩
  exact original_observers (key:=key) (mask:=mask) (byte:=b) r above rolesRead plan resources found licensed

end SourceWindow
#print axioms SourceWindow.feasible_observers
