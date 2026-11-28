import NeededGeometry
import WheelDirectory

open Editor Header Dynamic Acquisition FileReading
open private Row Row.tag Row.value Row.operand locatedRows rowsAt Image Image.ss Image.strtab
  Image.pool Image.dynamic unique geometryLoad geometryOwners geometryQuery imageAt image from Editor.Dynamic

namespace ForcedGeometry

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

deriving instance DecidableEq for Row

/-- Predict the active tag change with the original stopped rows. Only the original
    DYNAMIC window is compared with the requested tag assignment. Header, owner and
    load observations retain their original backing under both writes. -/
def certify (src : ByteArray) (tagPos newTag poolPos : Nat) (raw : ByteArray) :
    Option (Changed src (writes src tagPos newTag poolPos raw)) := do
  let ⟨tabs,hd⟩ ← (witness (readDirectory src)).toOption
  let ⟨(f,dyn,str),ho⟩ ← (witness ((geometryOwners tabs).run.run src)).toOption
  let a := dyn.file
  let puts := writes src tagPos newTag poolPos raw
  let ⟨original,hw⟩ ← (witness (wordsIn f (a.bytes src))).toOption
  let xs := original.dropLast
  let ⟨stop,_⟩ ← (witness (cellAt f (a.bytes src) xs.length)).toOption
  let i := (tagPos-a.pos)/(2*f.width)
  let replace (r : WordRow) := (newTag,r.2)
  let ys := xs.modify i replace
  let ⟨row⟩ ← verified (i < xs.length ∧ tagPos = a.pos+i*(2*f.width) ∧ newTag ≠ 0)
  let ⟨room,bp,bq⟩ ← verified (a.stop ≤ src.size ∧ tagPos+(format src).width ≤ src.size ∧ poolPos+raw.size ≤ src.size)
  let ⟨seen⟩ ← verified ((wordsIn f (Fit.projected src puts a)).toOption = some (ys ++ [(0,stop.2)]))
  let was := locatedRows f a xs
  let now := locatedRows f a ys
  let ⟨p,hp⟩ ← (witness (unique (was.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB")).toOption
  let ⟨l,hl⟩ ← (witness (unique (was.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ")).toOption
  let ⟨ptr,len⟩ ← verified (now.filter (fun r => Row.tag r == 5) = was.filter (fun r => Row.tag r == 5) ∧
    now.filter (fun r => Row.tag r == 10) = was.filter (fun r => Row.tag r == 10))
  let ⟨load,hload⟩ ← (witness ((geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run.run src)).toOption
  let new := (format src).encode newTag (format src).width
  have bound : tagPos+new.size ≤ src.size := by simpa [new,Editor.Dynamic.encode_size] using bp
  let ⟨free,free',ownerTrace,loadTrace⟩ ← verified (directoryFree src tagPos new.size ∧ directoryFree src poolPos raw.size ∧
    Fit.Local.permits (geometryOwners tabs).run src puts ∧ Fit.Local.permits (geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run src puts)
  have oldRows : rowsAt f a (a.bytes src) = Except.ok was := by simp only [rowsAt,hw,bind,Except.bind]; rfl
  have newRows : rowsAt f a (a.bytes (emit src puts)) = Except.ok now := by
    rw [Fit.window src puts a room]
    simp only [rowsAt,okOfSome seen,bind,Except.bind,List.dropLast_concat]; rfl
  have hdir := (NeededGeometry.dirs tagPos poolPos new raw bound bq free free').trans hd
  have oldGeometry := NeededGeometry.fromStages ho oldRows hp hl hload
  have newGeometry := NeededGeometry.fromStages ((Fit.Local.same _ _ _ ownerTrace).trans ho)
    newRows (ptr ▸ hp) (len ▸ hl) ((Fit.Local.same _ _ _ loadTrace).trans hload)
  let orig := Fit.Local.inFile (NeededGeometry.shape tabs f dyn str load p l was) src
  let fresh := Fit.Local.inFile (NeededGeometry.shape tabs f dyn str load p l now) (emit src puts)
  return ⟨orig,fresh,by simp only [image,imageAt,View.area_source,hd,oldGeometry,bind,Except.bind,pure,Except.pure];rfl,by
    change readDirectory (emit src puts) = _ at hdir
    change image (emit src puts) = _
    simp only [image,imageAt,View.area_source,hdir,newGeometry,bind,Except.bind,pure,Except.pure];rfl,rfl,rfl,rfl,rfl⟩

-- Connect the independently derived image to the smaller proposed interpreter.
theorem exactPrediction (c : Changed src ws) :
    Wheel.predicted src ws = some ⟨c.after,c.updated⟩ := by
  unfold Wheel.predicted Wheel.acquire
  have h : imageAt (View.schedule src ws) = .ok c.after := by
    simpa only [View.schedule_eq] using c.updated
  simp [witness_ok h,Except.toOption]

/-- Acquire exclusively with the original-directory and single-row construction. -/
def geometryFromSource (src : ByteArray) (tag next pool : Nat) (raw : ByteArray) :=
  (certify src tag next pool raw).map fun c =>
    (⟨c, exactPrediction c⟩ : {g : Changed src (writes src tag next pool raw) //
      Wheel.predicted src (writes src tag next pool raw) = some ⟨g.after,g.updated⟩})

end ForcedGeometry
