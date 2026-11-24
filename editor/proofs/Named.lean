import Public
open Editor Editor.Header Editor.Dynamic
open private readPath withPath withNamedInput require queryName Image Image.names Image.dynamic Image.strtab image from Editor.Dynamic
namespace Fit.Named
theorem fromRows {reversed : Bool} {src : ByteArray} {scope : Array Entry × ByteArray} {dyn str : Entry}
    (scopeEq : namedScope src = .ok scope)
    (first : namedIn scope ".dynamic" = .ok dyn) (data : dyn.kind ≠ 8)
    (second : namedIn scope ".dynstr" = .ok str)
    (strBound : str.file.stop ≤ src.size) (endByte : (str.file.bytes src)[(str.file.bytes src).size-1]? = some 0)
    (dynBound : dyn.file.stop ≤ src.size) (aligned : dyn.file.pos % (format src).width = 0)
    (words : queryWords (format src) (dyn.file.bytes src) = .ok rs)
    (order : pathRows rs = ordered reversed dependency offset)
    (needed : StringPool.lookup (str.file.bytes src) dependency = .ok provider)
    (path : StringPool.lookup (str.file.bytes src) offset = .ok value)
    (use : Entry → Entry → ByteArray → Except String α) :
    withPath src use = (do return some (← use dyn str value)) := by
  have h : readPath (str.file.bytes src) rs = .ok value := by
    cases reversed <;> simp [readPath,order,ordered,queryName,needed,path,Except.mapError,discard,bind,Except.bind,pure,Except.pure] <;> rfl
  simp only [withPath,withNamedInput,scopeEq,first,data,beq_iff_eq,ite_false,second,
    strBound,endByte,beq_self_eq_true,dynBound,aligned,decide_true,words,h,require,
    ite_true,bind,Except.bind,pure,Except.pure]

theorem both (allow : Bool) (src : ByteArray) (v : Image) (path : ByteArray) (names : Names)
    (geometry : image src = .ok v) (rows : Dynamic.read src = .ok names)
    (named : ∀ {α : Type} (use : Entry → Entry → ByteArray → Except String α),
      withPath src use = (do return some (← use (Image.dynamic v) (Image.strtab v) path))) :
    pathNames? src allow = .ok (some names) ∧ printPath? src = .ok (some path) := by
  have roles : Image.names v = .ok names := by simpa only [Dynamic.read,geometry,bind,Except.bind] using rows
  constructor
  · unfold pathNames?
    rw [named]
    simp [geometry,roles,require,bind,Except.bind,pure,Except.pure]
  · exact named _

theorem frames (src raw : ByteArray) (pos : Nat) (tab : Section.Table) (names : Entry)
    (room : pos+raw.size ≤ src.size) (free : directoryFree src pos raw.size = true)
    (rows : Section.rows src false = .ok tab)
    (table : Section.stringTable (src.extract 0 64) tab.2 = .ok names)
    (shstr : names.file.bytes (emit src [(pos,raw)]) = names.file.bytes src) :
    let out := emit src [(pos,raw)]
    namedScope out = .ok (tab.2,names.file.bytes src) ∧ format out = format src ∧ out.size = src.size := by
  intro out
  obtain ⟨a,b,c,start,size,hsrc,hout⟩ := splitWrite src raw pos room
  have hwrite : a++raw++c = out := hout
  have old : directoryFree (a++b++c) a.size b.size = true := by simpa only [hsrc,start,size] using free
  have past : 64 ≤ a.size := of_decide_eq_true (Bool.and_eq_true_iff.mp old).1
  have head := (Area.mk 0 64).bytes_replace a b raw c size.symm (.inl past)
  change (a++raw++c).extract 0 64 = (a++b++c).extract 0 64 at head
  rw [hsrc,hwrite] at head
  have r := Section.rows_frame a b raw c size.symm old false
  rw [hsrc,hwrite,rows] at r
  refine ⟨by simp [namedScope,r,head,table,bind,Except.bind,pure,Except.pure]; exact shstr,?_,?_⟩
  · have fmt (x : ByteArray) : format (x.extract 0 64) = format x := by
      have byte (i : Nat) (hi : i < 64) : (x.extract 0 64)[i]? = x[i]? := by
        by_cases h : i < x.size
        · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
        · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
      simp only [format,byte 4 (by decide),byte 5 (by decide)]
    rw [← fmt out,← fmt src,head]
  · rw [←hsrc,←hwrite]; simp [size]
end Fit.Named
