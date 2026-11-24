import Editor.Dynamic
import Frame
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Dynamic
open private Image Image.mk Image.ps Image.ss Image.metadata Image.load Image.dynamic Image.pointer Image.length Image.pool Image.strtab Image.active Image.names Row image rows programFor unique stringTag Row.tag Row.value from Editor.Dynamic
open private nameArea from Editor.Section
namespace DirectAcquisition

abbrev Directory := Section.Table × Section.Table

private def withPool (v : Image) (pool : ByteArray) :=
  Image.mk (Image.ss v) (Image.ps v) (Image.metadata v) (Image.strtab v) (Image.load v) (Image.dynamic v) (Image.pointer v) (Image.length v) (Image.active v) pool

/-- Re-elect structural success after changing only the string payload. -/
private theorem geometry {src out : ByteArray} {d : Directory} {dyn st owner : Entry} {v : Image}
    (directory : readDirectory src = .ok d) (freshDirectory : readDirectory out = .ok d)
    (ds : unique (d.2.2.toList.filter (·.kind == 6)) "requires one SHT_DYNAMIC" = .ok dyn)
    (link : d.2.2[dyn.info]? = some st) (pt : programFor d.1.2 dyn = .ok (some owner))
    (fmt : format out = format src) (active : dyn.file.bytes out = dyn.file.bytes src)
    (first : out[st.file.pos]? = src[st.file.pos]?)
    (last : out[st.file.stop-1]? = src[st.file.stop-1]?)
    (original : image src = .ok v) :
    image out = .ok (withPool v (st.file.bytes out)) := by
  have roweq : rows out dyn.file = rows src dyn.file := by simp only [rows,fmt,active]
  simp only [image,directory,freshDirectory,ds,link,pt,fmt,roweq,first,last,bind,Except.bind,
    Option.isNone,Bool.false_eq_true,ite_false,pure,Except.pure] at original ⊢
  repeat' (split at original <;> rename_i h <;> (try rw [h]) <;> try contradiction)
  all_goals cases original; rfl


private def namedAreas (src : ByteArray) (t : Section.Table) : List Area :=
  ⟨0,64⟩ :: ((Section.stringTable (src.extract 0 64) t.2).toOption.map Entry.file).toList

private def fieldAreas (d st : Entry) : List Area :=
  [d.file,⟨st.file.pos,1⟩,⟨st.file.stop-1,1⟩]

private theorem named_same {src out t} (name : ByteArray) (hs : Section.rows src false = .ok t)
    (ho : Section.rows out false = .ok t)
    (hold : ∀ a ∈ namedAreas src t, a.bytes out = a.bytes src) :
    Section.site out name = Section.site src name := by
  have head := hold ⟨0,64⟩ (by simp [namedAreas])
  change out.extract 0 64 = src.extract 0 64 at head
  simp only [Section.site,hs,ho,head,bind,Except.bind,nameArea]
  cases h : Section.stringTable (src.extract 0 64) t.2 with
  | error => rfl
  | ok n =>
    have equal := hold n.file (by simp [namedAreas,h,Except.toOption])
    simp only [pure,Except.pure,equal]

private theorem singleton (file : ByteArray) (i : Nat) :
    ((Area.mk i 1).bytes file)[0]? = file[i]? := by
  by_cases h : i < file.size
  · have room : 0 < ((Area.mk i 1).bytes file).size := by
      simp [Area.bytes,Area.stop,ByteArray.size_extract]; omega
    rw [getElem?_pos ((Area.mk i 1).bytes file) 0 room,getElem?_pos file i h]
    simp only [Area.bytes,ByteArray.getElem_extract,Nat.add_zero]
  · have room : ¬ 0 < ((Area.mk i 1).bytes file).size := by
      simp [Area.bytes,Area.stop,ByteArray.size_extract]; omega
    rw [getElem?_neg ((Area.mk i 1).bytes file) 0 room,getElem?_neg file i h]


private def Licensed (areas : List Area) (b : ByteArray) (ws : Writes) : Prop :=
  preserves b areas ws ∧ ∀ a ∈ areas, a.stop ≤ b.size

private theorem keeps {areas b ws} (h : Licensed areas b ws) (a : Area) (mem : a ∈ areas) :
    a.bytes (emit b ws) = a.bytes b := OldStorage.emit_keeps _ _ _ _ h.1 mem (h.2 _ mem)

private theorem unchangedFormat (pre old new tail : ByteArray) (width : new.size = old.size)
    (before : 64 ≤ pre.size) : format (pre++new++tail) = format (pre++old++tail) := by
  have byte (i) (h : i+1 ≤ pre.size) := (Area.mk i 1).bytes_replace pre old new tail width (.inl h)
  have small (i) (h : i+1 ≤ pre.size) := congrArg (fun (b : ByteArray) => b[0]?) (byte i h)
  simp only [singleton] at small
  simp only [format,small 4 (by omega),small 5 (by omega)]

private def mappedNames (rs : List Row) (wanted : Row → ByteArray) :=
  rs.map fun r => (Row.tag r,wanted r)

private theorem mapNames (pool : ByteArray) (rs : List Row) (wanted : Row → ByteArray)
    (views : ∀ r ∈ rs, StringPool.lookup pool (Row.value r) = .ok (wanted r)) :
    (rs.mapM (m := Except String) fun r => do return (Row.tag r,← StringPool.lookup pool (Row.value r))) =
      .ok (mappedNames rs wanted) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.mapM_cons,views r List.mem_cons_self,ih (fun x hx => views x (List.mem_cons_of_mem r hx))]
    rfl

private theorem inside (lead part tail : ByteArray) :
    (Area.mk lead.size part.size).bytes (lead++part++tail) = part := by
  simp only [Area.bytes,Area.stop,←ByteArray.size_append,ByteArray.extract_append_size_left]
  exact ByteArray.extract_append_eq_right rfl (by simp)

/-- All facts before the conclusion are source elections, original strings, room, or
    agreement between the proposed raw assignment and original subscribed bytes. -/
theorem fittingRead (lead pre old name post trail : ByteArray) (d : Directory) (dyn st owner : Entry)
    (v : Image) (sectionName : ByteArray) (wanted : Row → ByteArray)
    (fits : name.size < old.size ∨ name.size = old.size) (clean : 0 ∉ name.data) :
    let filePre := lead++pre; let suffix_ := post++trail
    let src := filePre++old.push 0++suffix_; let raw := StringPool.fillPath old name
    let ws : Writes := [(filePre.size,raw)]
    let out := emit src ws
    let rs := (Image.active v).filter (fun r => stringTag (Row.tag r))
    Section.rows src false = .ok d.2 →
    readDirectory src = .ok d →
    unique (d.2.2.toList.filter (·.kind == 6)) "requires one SHT_DYNAMIC" = .ok dyn →
    d.2.2[dyn.info]? = some st → programFor d.1.2 dyn = .ok (some owner) →
    image src = .ok v →
    st.file = ⟨lead.size,(pre++old.push 0++post).size⟩ →
    directoryFree src filePre.size (old.push 0).size →
    Licensed (namedAreas src d.2) src ws → Licensed (fieldAreas dyn st) src ws →
    (∀ r ∈ rs, (Row.tag r = 29 ∧ Row.value r = pre.size ∧ wanted r = name) ∨
      (Row.tag r ≠ 29 ∧ StringPool.lookup pre (Row.value r) = .ok (wanted r))) →
    Section.site out sectionName = Section.site src sectionName ∧
    Dynamic.read out = .ok (mappedNames rs wanted) ∧
    Dynamic.pathNames? out = .ok (some (mappedNames rs wanted)) := by
  intro filePre suffix_ src raw ws out rs ht hd ds link pt original file free hn hg reads
  have written : out = filePre++raw++suffix_ := StringPool.fillPath_copy filePre old name suffix_ old.size
  have width : raw.size = (old.push 0).size := by simp [raw]
  have dir : readDirectory out = .ok d := by
    rw [written]; exact (directoryFrame false _ _ _ _ width free).trans hd
  have table : Section.rows out false = .ok d.2 := by
    rw [written]; exact (Section.rows_frame _ _ _ _ width free false).trans ht
  have fmt : format out = format src := by
    rw [written]; exact unchangedFormat _ _ _ _ width (of_decide_eq_true (Bool.and_eq_true_iff.mp free).1)
  have wire := keeps hg dyn.file (by simp [fieldAreas])
  have first := keeps hg ⟨st.file.pos,1⟩ (by simp [fieldAreas])
  have last := keeps hg ⟨st.file.stop-1,1⟩ (by simp [fieldAreas])
  have first := congrArg (fun b : ByteArray => b[0]?) first
  have last := congrArg (fun b : ByteArray => b[0]?) last
  simp only [singleton] at first last
  have im := geometry hd dir ds link pt fmt wire first last original
  have pool : st.file.bytes out = pre++raw++post := by
    rw [written,file]
    have size : (pre++old.push 0++post).size = (pre++raw++post).size := by simp [width]
    rw [size]
    simpa only [filePre,suffix_,ByteArray.append_assoc] using inside lead (pre++raw++post) trail
  have want : Dynamic.read out = .ok (mappedNames rs wanted) := by
    simp only [Dynamic.read,im,bind,Except.bind,Image.names,withPool,pool]
    apply mapNames
    intro r hr
    rcases reads r hr with ⟨_,index,text⟩ | ⟨_,prior⟩
    · rw [index,text]
      exact StringPool.fillPath_reads _ _ _ _ _ (by simpa using fits) clean
    · exact StringPool.retained _ _ (StringPool.retained _ _ prior)
  refine ⟨named_same sectionName ht table (keeps hn),want,?_⟩
  simp [Dynamic.pathNames?,want,pure,Except.pure]

end DirectAcquisition
