import Editor.Dynamic
open Editor Header
namespace Editor.Dynamic

/-- Source scalar reads through these original rows are supported at their new offsets. -/
private def SameCells (f : Format) (a b : ByteArray) (i j count : Nat) : Prop :=
  ∀ k, k+f.width ≤ count*(2*f.width) → f.read b (j+k) f.width = f.read a (i+k) f.width

private theorem scan_frame (f : Format) (a b : ByteArray) (n m i j : Nat) (acc extra got : List WordRow)
    (ok : scanWords f a n i acc = .ok got) (room : n ≤ m) (reads : SameCells f a b i j n) :
    scanWords f b m j (acc++extra) = .ok (extra.reverse ++ got) := by
  induction n generalizing m i j acc got with
  | zero => simp [scanWords] at ok
  | succ n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have ht := reads 0 (by simp only [Nat.succ_mul]; omega)
    have hv := reads f.width (by simp only [Nat.succ_mul]; omega)
    simp only [Nat.add_zero] at ht
    rw [scanWords,ht,hv]
    rw [scanWords] at ok
    cases tag : f.read a i f.width with
    | error msg => simp [tag,bind,Except.bind] at ok
    | ok t =>
      cases val : f.read a (i+f.width) f.width with
      | error msg => simp [tag,val,bind,Except.bind] at ok
      | ok v =>
        simp only [tag,val,bind,Except.bind] at ok ⊢
        split at ok
        · rename_i stop
          simp only [stop,↓reduceIte,pure,Except.pure,Except.ok.injEq] at ok ⊢
          subst got; simp
        · rename_i more
          simp only [more]
          apply ih _ _ _ ((t,v)::acc) _ ok (by omega)
          intro k hk
          simpa only [Nat.add_assoc] using reads (2*f.width+k) (by rw [Nat.succ_mul n (2*f.width)]; omega)
private theorem word_window (src : ByteArray) (p w : Nat) (ok : p+w≤src.size) (be : Bool) :
    Header.word src p w be = Header.word (src.extract p (p+w)) 0 w be := by
  have sz : (src.extract p (p+w)).size = w := by simp [ByteArray.size_extract,Nat.min_eq_left ok]
  simp [Header.word,sz,Nat.not_lt_of_ge ok]
  rw [← List.foldl_attach (l := List.range' 0 w), ← List.foldl_attach (l := List.range' 0 w) (f := fun acc i => acc*256+(src.extract p (p+w))[if be = true then i else w-1-i]!.toNat)]
  congr 2
  funext _ i
  have hi := (List.mem_range'_1.mp i.property).2
  let k := if be then i.val else w-1-i.val
  have hk : k < w := by dsimp [k]; split <;> omega
  change _ + src[p+k]!.toNat = _ + (src.extract p (p+w))[k]!.toNat
  rw [getElem!_pos src (p+k) (by omega),getElem!_pos _ k (by omega),ByteArray.getElem_extract]

private theorem in_buffer (f : Format) (pre a post : ByteArray) (k : Nat) (fit : k+f.width ≤ a.size) :
    f.read (pre++a++post) (pre.size+k) f.width = f.read a k f.width := by
  have end_ : pre.size+k+f.width = pre.size+(k+f.width) := by omega
  unfold Format.read
  rw [word_window _ _ _ (by simp; omega),word_window a _ _ fit,end_,ByteArray.append_assoc,
    ByteArray.extract_append_size_add,ByteArray.extract_append]
  simp [Nat.sub_eq_zero_of_le fit,Nat.sub_eq_zero_of_le (show k ≤ a.size by omega)]

private def cell21 (f : Format) := f.encode 21 f.width ++ f.encode 0 f.width
private instance (x : Except String Nat) (n : Nat) : Decidable (x = .ok n) :=
  match x with
  | .ok v => decidable_of_iff (v=n) ⟨congrArg Except.ok,Except.ok.inj⟩
  | .error _ => .isFalse (by intro h; cases h)
private theorem debug_cell (f : Format) : (cell21 f).size = 2*f.width ∧
    f.read (cell21 f) 0 f.width = .ok 21 ∧ f.read (cell21 f) f.width f.width = .ok 0 := by
  rcases f with ⟨wide,big⟩; cases wide <;> cases big <;> decide +kernel

private theorem width_pos (f : Format) : 0 < 2*f.width := by
  rcases f with ⟨wide,big⟩; cases wide <;> cases big <;> decide

private theorem scan_part (f : Format) (a pre post : ByteArray) (n m : Nat) (got extra : List WordRow)
    (ok : scanWords f a n 0 [] = .ok got) (enough : n ≤ m) (fits : n*(2*f.width) ≤ a.size) :
    scanWords f (pre++a++post) m pre.size extra = .ok (extra.reverse++got) := by
  apply scan_frame f a _ n m 0 pre.size [] extra got ok enough
  intro k hk
  simpa only [Nat.zero_add] using in_buffer f pre a post k (by omega)

private theorem words_of_scan (f : Format) (b : ByteArray) (n : Nat) (size : b.size = n*(2*f.width)) :
    wordsIn f b = scanWords f b n 0 [] := by
  unfold wordsIn
  dsimp only
  rw [size,Nat.mul_mod_left,Nat.mul_div_left n (width_pos f)]
  rfl

private theorem reparse (f : Format) (active spare rest : ByteArray) (old : List WordRow) (slots : Nat)
    (size : active.size = old.length*(2*f.width)) (vacancy : spare.size = 2*f.width)
    (whole : rest.size = slots*(2*f.width)) (source : wordsIn f active = .ok old) :
    wordsIn f ((active++spare)++rest) = .ok old ∧
    wordsIn f ((cell21 f ++ active)++rest) = .ok ((21,0)::old) := by
  rw [words_of_scan f _ _ size] at source
  have ⟨cell,tag,value⟩ := debug_cell f
  have a : (active++spare++rest).size = (old.length+slots+1)*(2*f.width) := by
    simp only [ByteArray.size_append,size,vacancy,whole,Nat.succ_mul (old.length+slots),Nat.add_mul]; omega
  have b : (cell21 f++active++rest).size = (old.length+slots+1)*(2*f.width) := by
    simp only [ByteArray.size_append,cell,size,whole,Nat.succ_mul (old.length+slots),Nat.add_mul]; omega
  rw [words_of_scan f _ _ a,words_of_scan f _ _ b]
  constructor
  · simpa [ByteArray.append_assoc] using scan_part f active .empty (spare++rest) old.length (old.length+slots+1) old [] source (by omega) (Nat.le_of_eq size.symm)
  · have r (k : Nat) (h : k+f.width ≤ (cell21 f).size) :
        f.read (cell21 f++active++rest) k f.width = f.read (cell21 f) k f.width := by
      simpa [ByteArray.append_assoc] using in_buffer f .empty (cell21 f) (active++rest) k h
    rw [scanWords,r 0 (by rw [cell]; omega),tag]
    simp only [bind,Except.bind,Nat.zero_add]
    rw [r f.width (by rw [cell]; omega),value]
    change scanWords f (cell21 f ++ active ++ rest) (old.length+slots) (2*f.width) [(21,0)] = _
    simpa [cell] using scan_part f active (cell21 f) rest old.length (old.length+slots) old [(21,0)] source (by omega) (Nat.le_of_eq size.symm)

private theorem middle (pre a end_ : ByteArray) :
    (pre++a++end_).extract pre.size (pre.size+a.size) = a := by
  rw [←ByteArray.size_append,ByteArray.extract_append_size_left,ByteArray.extract_append_eq_right rfl (by simp)]

private theorem prefix_frame (pre was now post : ByteArray) (s : Section.Site) (t : Section.Table)
    (width : now.size = was.size) (free : directoryFree (pre++was++post) pre.size was.size)
    (named : Section.site (pre++was++post) ".dynamic".toUTF8 = .ok s)
    (site : prefixSite (pre++was++post) = .ok (s,t))
    (apart : s.names.stop ≤ pre.size ∨ pre.size+was.size ≤ s.names.pos) :
    prefixSite (pre++now++post) = .ok (s,t) ∧ format (pre++now++post) = format (pre++was++post) := by
  have ns := Section.site_frame _ _ _ _ _ s width free named apart
  have table := Section.rows_frame _ _ _ _ width free true
  constructor
  · simpa only [prefixSite,named,ns,table] using site
  · have lower : 64 ≤ pre.size := of_decide_eq_true (Bool.and_eq_true_iff.mp free).1
    have byte (w i) (lo : i < pre.size) : ((pre++w++post).data)[i]? = pre.data[i]? := by
      simp [ByteArray.data_append,Array.getElem?_append_left,lo]
    have arr (b : ByteArray) (i : Nat) : b[i]? = b.data[i]? := by
      by_cases h : i < b.size
      · rw [getElem?_pos b i h,getElem?_pos b.data _ h]; rfl
      · rw [getElem?_neg b i h,getElem?_neg b.data _ h]
    simp only [format,arr,byte now 4 (by omega),byte was 4 (by omega),byte now 5 (by omega),byte was 5 (by omega)]

private theorem write_middle (pre old raw post : ByteArray) (h : raw.size=old.size) :
    raw.copySlice 0 (pre++old++post) pre.size raw.size = pre++raw++post := by
  rw [ByteArray.copySlice_eq_append]
  have hp : (pre++old++post).extract 0 pre.size = pre := by
    rw [ByteArray.append_assoc,ByteArray.extract_append_eq_left rfl]
  have hs : (pre++old++post).extract (pre.size+old.size) (pre++old++post).size = post := by
    rw [←ByteArray.size_append,ByteArray.extract_append_eq_right rfl (by simp)]
  change (pre++old++post).extract 0 pre.size ++ raw.extract 0 (0+raw.size) ++
    (pre++old++post).extract (pre.size + min raw.size (raw.size-0)) (pre++old++post).size = _
  rw [hp,Nat.zero_add,Nat.sub_zero,Nat.min_self,ByteArray.extract_zero_size,h,hs]

/-- In-place DEBUG insertion on a source with at least one whole spare row after its
    active table. The original first NULL's value and every earlier value survive. -/
theorem addDebug_spare (pre active spare rest post : ByteArray) (slots : Nat) (s : Section.Site) (t : Section.Table)
    (old : List WordRow)
    (src : ByteArray) (file : src = pre++(active++spare)++(rest++post))
    (source : wordsIn (format src) active = .ok old)
    (size : active.size = old.length*(2*(format src).width)) (vacancy : spare.size = 2*(format src).width)
    (whole : rest.size = slots*(2*(format src).width)) (area : s.entry.file = ⟨pre.size,(active++spare++rest).size⟩)
    (named : Section.site src ".dynamic".toUTF8 = .ok s) (site : prefixSite src = .ok (s,t))
    (apart : s.names.stop ≤ pre.size ∨ pre.size+(active++spare).size ≤ s.names.pos)
    (free : directoryFree src pre.size (active++spare).size)
    (permission : prefixPermission src t.2 s.table.2 s.entry old [(21,0)] (prefixPayload src s.entry old [(21,0)]) = .ok ())
    (absent : old.any (fun r => r.1 == 21) = false) :
    let out := pre ++ prefixBytes (format src) [(21,0)] active ++ (rest++post)
    prefixWords src = .ok old ∧ addDebug src = .ok out ∧ prefixWords out = .ok ((21,0)::old) := by
  let f := format src
  let raw := cell21 f ++ active
  have sourceBytes : s.entry.file.bytes src = active++spare++rest := by
    rw [area,file]; simpa only [ByteArray.append_assoc] using middle pre ((active++spare)++rest) post
  have width : raw.size = (active++spare).size := by simp [raw,(debug_cell f).1,vacancy,Nat.add_comm,f]
  have sourcePart : src.extract pre.size (pre.size+active.size) = active := by
    rw [file]
    simpa only [ByteArray.append_assoc] using middle pre active (spare++(rest++post))
  have payload : prefixPayload src s.entry old [(21,0)] = raw := by
    simp only [prefixPayload,area,←size,sourcePart,prefixBytes,List.foldr_cons,List.foldr_nil,raw,cell21,f]
  have write : raw.copySlice 0 src pre.size raw.size = pre++raw++(rest++post) := by
    rw [file]; exact write_middle pre _ raw (rest++post) width
  have frame := prefix_frame pre (active++spare) raw (rest++post) s t width (file ▸ free) (file ▸ named) (file ▸ site) apart
  rw [←file] at frame
  have rawAt : s.entry.file.bytes (pre++raw++(rest++post)) = raw++rest := by
    rw [area,ByteArray.size_append,←width,←ByteArray.size_append]; simpa only [ByteArray.append_assoc] using middle pre (raw++rest) post
  obtain ⟨oldRead,newRead⟩ := reparse f active spare rest old slots size vacancy whole source
  have fresh : prefixWords (pre++raw++(rest++post)) = .ok ((21,0)::old) := by
    simp only [prefixWords,frame.1,bind,Except.bind,frame.2,rawAt]
    exact newRead
  change wordsIn (format src) _ = _ at oldRead
  refine ⟨?_,?_,fresh⟩
  · simp only [prefixWords,site,bind,Except.bind,sourceBytes,oldRead]
  have insert : insertPrefix src t.2 s.table.2 s.entry old [(21,0)] = .ok (pre++raw++(rest++post)) := by
    rw [insertPrefix,permission]
    simp only [bind,Except.bind,pure,Except.pure,payload,area,write]
  have input : wordsIn (format src) (s.entry.file.bytes src) = .ok old := sourceBytes ▸ oldRead
  simp only [addDebug,checkedDebug,witness_ok site,bind,Except.bind,witness_ok input,absent,
    Bool.false_eq_true,↓reduceDIte,insert,witness_ok fresh,debugWords,↓reduceIte,pure,Except.pure]
  rfl
end Editor.Dynamic
