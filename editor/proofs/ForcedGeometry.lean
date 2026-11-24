import NeededGeometry

open Editor Header Dynamic Acquisition FileReading
open private Row Row.tag Row.value Row.operand locatedRows rowsAt Image Image.ss Image.strtab
  Image.pool Image.dynamic unique geometryLoad geometryOwners geometryQuery image from Editor.Dynamic

namespace ForcedGeometry

theorem changedLiveRowTable : type_of% @Editor.Dynamic.changedLiveRowTable := @Editor.Dynamic.changedLiveRowTable

def writes (src : ByteArray) (tagPos newTag poolPos : Nat) (raw : ByteArray) : Writes :=
  [(tagPos,(format src).encode newTag (format src).width),(poolPos,raw)]

structure Changed (src : ByteArray) (ws : Writes) where
  (before after : Image)
  original : image src = .ok before
  updated : image (emit src ws) = .ok after
  sections : Image.ss after = Image.ss before
  owner : Image.dynamic after = Image.dynamic before
  strtab : Image.strtab after = Image.strtab before
  pool : Image.pool after = (Image.strtab before).file.bytes (emit src ws)

/-- Preserve the elected images while transporting only the equations about written bytes. -/
def Changed.reframe (g : Changed src actual) (eq : ws = actual) : Changed src ws :=
  ⟨g.before,g.after,g.original,by rw [eq];exact g.updated,g.sections,g.owner,g.strtab,by rw [eq];exact g.pool⟩

private theorem away (b raw : ByteArray) (pos : Nat) (a : Area) (room : pos+raw.size ≤ b.size)
    (apart : a.stop ≤ pos ∨ pos+raw.size ≤ a.pos) :
    a.bytes (raw.copySlice 0 b pos raw.size) = a.bytes b := by
  obtain ⟨pre,old,post,start,width,source,emitted⟩ := splitWrite b raw pos room
  rw [←emitted,←source]
  exact a.bytes_replace pre old raw post width.symm (by simpa only [start,width] using apart)

deriving instance DecidableEq for Row

/-- The only new cell consulted is the proposed tag paired with its original operand. -/
def certify (src : ByteArray) (tagPos newTag poolPos : Nat) (raw : ByteArray) :
    Option (Changed src (writes src tagPos newTag poolPos raw)) := do
  let ⟨tabs,hd⟩ ← (witness (readDirectory src)).toOption
  let ⟨(f,dyn,str),ho⟩ ← (witness ((geometryOwners tabs).run.run src)).toOption
  let a := dyn.file
  let b := a.bytes src
  let ⟨ws,hw⟩ ← (witness (wordsIn f b)).toOption
  let xs := ws.dropLast
  let (_,term) ← ws.getLast?
  let i := (tagPos-a.pos)/(2*f.width)
  let ⟨inside⟩ ← verified (i < xs.length)
  let left := b.extract 0 (i*(2*f.width))
  let tag := b.extract left.size (left.size+f.width)
  let val := b.extract (left.size+f.width) (left.size+2*f.width)
  let tail := b.extract (left.size+2*f.width) b.size
  let new := (format src).encode newTag (format src).width
  let n := b.size/(2*f.width)
  let ⟨body,start,oldSize,newSize,whole,room⟩ ← verified (b = left++(tag++val)++tail ∧
    left.size = i*(2*f.width) ∧ (tag++val).size = 2*f.width ∧ (new++val).size = 2*f.width ∧
    b.size = n*(2*f.width) ∧ xs.length < n)
  let ⟨active,live,cells,stop,wire⟩ ← verified ((∀ r ∈ xs, r.1 ≠ 0) ∧ newTag ≠ 0 ∧
    (∀ j ∈ List.range xs.length, (cellAt f b j).toOption = xs[j]?) ∧
    (cellAt f b xs.length).toOption = some (0,term) ∧ (cellAt f (new++val) 0).toOption = some (newTag,xs[i].2))
  let step (r : WordRow) := (newTag,r.2)
  have change := changedLiveRowTable f left (tag++val) (new++val) tail step xs term n i inside start
    oldSize newSize (body ▸ whole) room active live (body ▸ fun j hj =>
      okOfSome ((cells j (List.mem_range.mpr hj)).trans (List.getElem?_eq_getElem hj))) (body ▸ okOfSome stop) (okOfSome wire)
  let was := locatedRows f a xs
  let now := locatedRows f a (xs.modify i step)
  let ⟨p,hp⟩ ← (witness (unique (was.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB")).toOption
  let ⟨l,hl⟩ ← (witness (unique (was.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ")).toOption
  let ⟨ptr,len⟩ ← verified (now.filter (fun r => Row.tag r == 5) = was.filter (fun r => Row.tag r == 5) ∧
    now.filter (fun r => Row.tag r == 10) = was.filter (fun r => Row.tag r == 10))
  let ⟨load,hload⟩ ← (witness ((geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run.run src)).toOption
  let puts := writes src tagPos newTag poolPos raw
  let ⟨place,width,bounds,bp,bq,separate⟩ ← verified (tagPos = a.pos+left.size ∧ new.size = tag.size ∧
    a.stop ≤ src.size ∧ tagPos+new.size ≤ src.size ∧ poolPos+raw.size ≤ src.size ∧
    (a.stop ≤ poolPos ∨ poolPos+raw.size ≤ a.pos))
  let ⟨free,free',ownerTrace,loadTrace⟩ ← verified (directoryFree src tagPos new.size ∧ directoryFree src poolPos raw.size ∧
    Fit.Local.permits (geometryOwners tabs).run src puts ∧ Fit.Local.permits (geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run src puts)
  let mid := new.copySlice 0 src tagPos new.size
  have sameSize : mid.size = src.size := by simp [mid,ByteArray.copySlice_eq_append,ByteArray.size_extract];omega
  have tagUpdate := NeededGeometry.tableWrite src a left tag (val++tail) new bounds
    (by simpa only [ByteArray.append_assoc] using body) width
  have finalTable : a.bytes (emit src puts) = left++(new++val)++tail := by
    change a.bytes (raw.copySlice 0 mid poolPos raw.size) = _
    rw [away _ _ _ _ (sameSize ▸ bq) separate]
    simpa only [mid,place,ByteArray.append_assoc] using tagUpdate
  have oldRows : rowsAt f a b = Except.ok was := by simp only [rowsAt,hw,bind,Except.bind]; rfl
  have newRows : rowsAt f a (a.bytes (emit src puts)) = Except.ok now := by
    simp only [rowsAt,finalTable,change,bind,Except.bind,List.dropLast_concat]; rfl
  have hdir := (NeededGeometry.dirs tagPos poolPos new raw bp bq free free').trans hd
  have oldGeometry := NeededGeometry.fromStages ho oldRows hp hl hload
  have newGeometry := NeededGeometry.fromStages ((Fit.Local.same _ _ _ ownerTrace).trans ho)
    newRows (ptr ▸ hp) (len ▸ hl) ((Fit.Local.same _ _ _ loadTrace).trans hload)
  let orig := Fit.Local.inFile (NeededGeometry.shape tabs f dyn str load p l was) src
  let fresh := Fit.Local.inFile (NeededGeometry.shape tabs f dyn str load p l now) (emit src puts)
  return ⟨orig,fresh,by simp only [image,hd,oldGeometry,bind,Except.bind,pure,Except.pure];rfl,by
    change readDirectory (emit src puts) = _ at hdir
    change image (emit src puts) = _
    simp only [image,hdir,newGeometry,bind,Except.bind,pure,Except.pure];rfl,rfl,rfl,rfl,rfl⟩

end ForcedGeometry
