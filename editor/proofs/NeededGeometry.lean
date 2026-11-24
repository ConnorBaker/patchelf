import FileReading
import Editor.DynamicPrefixProof

/-! Elect the original DYNAMIC and string pool. Two resident index writes retain the owners and change the selected NEEDED row. -/

open Editor Editor.Header Editor.Dynamic Acquisition FileReading
open private write_middle middle scan_list from Editor.DynamicPrefixProof
open private Row Row.tag Row.value Row.operand locatedRows rowsAt Row.mk Image Image.mk Image.ss
  Image.ps Image.active Image.length Image.strtab Image.pool Image.dynamic Image.pointer Image.load
  Image.metadata unique geometryLoad geometryOwners geometryQuery image Image.references Operand
  Operand.offset Operand.index Operand.width Operand.role Reference Reference.name Reference.toOperand from Editor.Dynamic
open private atIndex stored from Editor.StringPool

namespace NeededGeometry

theorem tableWrite (b : ByteArray) (a : Area) (left old tail raw : ByteArray)
    (room : a.stop ≤ b.size) (table : a.bytes b = left++old++tail) (width : raw.size=old.size) :
    a.bytes (raw.copySlice 0 b (a.pos+left.size) raw.size) = left++raw++tail := by
  let pre := b.extract 0 a.pos
  let post := b.extract a.stop b.size
  have base : pre.size = a.pos := by simp [pre,ByteArray.size_extract,Nat.min_eq_left (show a.pos ≤ b.size by unfold Area.stop at room;omega)]
  have span : a.len = (left++old++tail).size := by
    have h := congrArg ByteArray.size table
    simp only [Area.bytes,ByteArray.size_extract,Nat.min_eq_left room] at h
    unfold Area.stop at h; omega
  have join : pre ++ (left++old++tail) ++ post = b := by
    rw [←table]
    simp [pre,post,Area.bytes,ByteArray.extract_append_extract,Area.stop]
  have src : (pre++left)++old++(tail++post) = b := by simpa only [ByteArray.append_assoc] using join
  have put := write_middle (pre++left) old raw (tail++post) width
  rw [src,ByteArray.size_append,base] at put
  rw [put]
  have dims : a = ⟨pre.size,(left++raw++tail).size⟩ := by
    cases a; simp_all [ByteArray.size_append]
  rw [dims]
  simpa only [Area.bytes,Area.stop,ByteArray.append_assoc] using middle pre (left++raw++tail) post

private theorem oneDirectory (src raw : ByteArray) (i : Nat) (bound : i+raw.size ≤ src.size)
    (free : directoryFree src i raw.size) :
    readDirectory (raw.copySlice 0 src i raw.size) = readDirectory src := by
  obtain ⟨pre,old,post,start,width,rfl,put⟩ := splitWrite src raw i bound
  rw [←put]
  exact directoryFrame false _ _ _ _ width.symm (by simpa [start,width] using free)

theorem dirs {src : ByteArray} (p q : Nat) (v n : ByteArray)
    (bp : p+v.size ≤ src.size) (bq : q+n.size ≤ src.size)
    (vp : directoryFree src p v.size) (np : directoryFree src q n.size) :
    readDirectory (emit src [(p,v),(q,n)]) = readDirectory src := by
  let b := v.copySlice 0 src p v.size
  have sz : b.size = src.size := by simp [b,ByteArray.copySlice_eq_append,ByteArray.size_extract];omega
  have headFrame := (Area.mk 0 64).bytes_replace
  obtain ⟨pre,old,post,start,width,join,put⟩ := splitWrite src v p bp
  have low : 64 ≤ p := of_decide_eq_true (Bool.and_eq_true_iff.mp vp).1
  have h := headFrame pre old v post width.symm (Or.inl (show (Area.mk 0 64).stop ≤ pre.size by simpa [start,Area.stop] using low))
  change _ = _ at h
  have head : b.extract 0 64 = src.extract 0 64 := by simpa only [Area.bytes,Area.stop,Nat.zero_add,put,join,b] using h
  have second : directoryFree b q n.size := by simpa only [directoryFree,head] using np
  exact (oneDirectory b n q (sz ▸ bq) second).trans (oneDirectory src v p bp vp)

/-- The first NEEDED operand, the surrounding decoded rows and the untouched terminating entry. -/
structure Window (src : ByteArray) (f : Format) (a : Area) where
  (left was tail : ByteArray)
  (before after : List WordRow)
  (old terminal slots : Nat)
  room : a.stop ≤ src.size
  table : a.bytes src = (left ++ f.encode 1 f.width) ++ was ++ tail
  start : left.size = before.length*(2*f.width)
  width : was.size = f.width
  whole : (a.bytes src).size = slots*(2*f.width)
  activeRoom : (before ++ (1,old)::after).length < slots
  live : ∀ r ∈ before ++ (1,old)::after, r.1 ≠ 0
  cells : ∀ j (hj : j < (before ++ (1,old)::after).length),
    cellAt f (a.bytes src) j = .ok ((before ++ (1,old)::after)[j])
  stopped : cellAt f (a.bytes src) (before ++ (1,old)::after).length = .ok (0,terminal)

def Window.pos (q : Window src f a) := a.pos + (q.left++f.encode 1 f.width).size

def Window.active (q : Window src f a) (val : Nat) := locatedRows f a (q.before++(1,val)::q.after)

theorem Window.unchangedOwners (q : Window src f a) (x y tag : Nat) (other : tag ≠ 1) :
    (q.active x).filter (fun r => Row.tag r == tag) = (q.active y).filter (fun r => Row.tag r == tag) := by
  simp [active,locatedRows,List.zipIdx_append,List.zipIdx_cons,List.filter_append,Ne.symm other]

theorem Window.read (q : Window src f a) :
    rowsAt f a (a.bytes src) = .ok (q.active q.old) := by
  let xs := q.before++(1,q.old)::q.after
  have words : wordsIn f (a.bytes src) = .ok (xs++[(0,q.terminal)]) := by
    rw [words_of_scan _ _ _ q.whole]
    exact scan_list _ _ xs _ _ 0 [] q.activeRoom q.live (by simpa only [Nat.zero_add] using q.cells) (by simpa only [Nat.zero_add] using q.stopped)
  simp only [rowsAt,words,bind,Except.bind,List.dropLast_concat]
  rfl

theorem Window.written (q : Window src f a) (p : Nat) (v : ByteArray) (n : Nat)
    (bound : n < 256^f.width) (keep : preserves src [a] [(p,v)] = true) :
    let out := emit src [(p,v),(q.pos,f.encode n f.width)]
    rowsAt f a (a.bytes out) = .ok (q.active n) := by
  let xs := q.before++(1,q.old)::q.after
  let i := q.before.length
  let was := (q.left++f.encode 1 f.width)++q.was++q.tail
  let raw := f.encode n f.width
  let mid := emit src [(p,v)]
  have retained : a.bytes mid = was := (OldStorage.emit_keeps src _ [a] a keep (by simp) q.room).trans q.table
  have grows : src.size ≤ mid.size := by simp [mid,emit,ByteArray.copySlice_eq_append,ByteArray.size_extract];omega
  have h := tableWrite mid a (q.left++f.encode 1 f.width) q.was q.tail raw (Nat.le_trans q.room grows) retained
    (by simp [raw,encode_size,q.width])
  have inside : i < xs.length := by simp [i,xs]
  have inp : xs[i] = (1,q.old) := by simp [xs,i]
  have change := changedValueTable f q.left (f.encode 1 f.width) q.was raw q.tail (fun _ => n) xs q.terminal q.slots i
    inside q.start (encode_size ..) q.width (encode_size ..) (q.table ▸ q.whole) q.activeRoom q.live
    (q.table ▸ q.cells) (q.table ▸ q.stopped) (by simpa only [inp] using wireFits f 1 n (by decide) bound)
  have modified : xs.modify i (fun r => (r.1,n)) = q.before++(1,n)::q.after := by
    simp [xs,i,List.modify_eq_set]
  simp only [modified] at change
  intro out
  change rowsAt f a (a.bytes (raw.copySlice 0 mid (a.pos+(q.left++f.encode 1 f.width).size) raw.size)) = _
  rw [h]
  simp only [rowsAt,change,bind,Except.bind,List.dropLast_concat]
  rfl

theorem Window.mapNeeded (q : Window src f a) (n : Nat)
    (one : ∀ r ∈ q.before++q.after, r.1 ≠ 1) :
    q.active n = (q.active q.old).map (fun r => if Row.tag r == 1 then Row.mk (Row.tag r) n (Row.operand r) else r) := by
  have keep (xs : List WordRow) (i : Nat) (other : ∀ r ∈ xs, r.1 ≠ 1) :
      (xs.zipIdx i).map (fun (r,j) => Row.mk r.1 r.2 (a.pos+(2*j+1)*f.width)) =
      (xs.zipIdx i).map (fun (r,j) => if r.1 == 1 then Row.mk r.1 n (a.pos+(2*j+1)*f.width) else Row.mk r.1 r.2 (a.pos+(2*j+1)*f.width)) := by
    apply List.map_congr_left
    rintro ⟨r,j⟩ hj
    simp [other r (List.fst_mem_of_mem_zipIdx hj)]
  simp only [active,locatedRows,List.zipIdx_append,List.zipIdx_cons,List.map_append,List.map_cons,List.map_map]
  dsimp
  congr 1
  · exact keep q.before _ (fun r h => one r (List.mem_append_left _ h))
  · congr 1
    exact keep q.after _ (fun r h => one r (List.mem_append_right _ h))

private theorem readingFetch (b : ByteArray) (a : Area) : (fetch a).run.run b = .ok (a.bytes b) := rfl

private theorem readingLift (b : ByteArray) (e : Except String α) : (liftM e : Reading α).run.run b = e := by cases e <;> rfl

def shape (tables : Section.Table × Section.Table) (f : Format) (dyn str load : Entry) (p l : Row) (active : List Row) :=
  Image.mk tables.2.2 tables.1.2 [⟨0,f.headerSize⟩,tables.1.1,tables.2.1] str load dyn p l active .empty

theorem fromStages {src tables f dyn str active p l load}
    (before : (geometryOwners tables).run.run src = .ok (f,dyn,str))
    (rows : rowsAt f dyn.file (dyn.file.bytes src) = .ok active)
    (ptr : unique (active.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB" = .ok p)
    (len : unique (active.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ" = .ok l)
    (after : (geometryLoad tables ⟨0,f.headerSize⟩ dyn str p l).run.run src = .ok load) :
    (geometryQuery tables).run.run src = .ok (shape tables f dyn str load p l active) := by
  rcases tables with ⟨⟨pht,ps⟩,sht,ss⟩
  change eval src (geometryQuery _) = _
  simp only [geometryQuery,evalBind,before,okBind,readingFetch,readingLift,rows,ptr,len,after]
  rfl

def assignment (q : Window src f a) (p : Nat) (v : ByteArray) (n : Nat) : Writes :=
  [(p,v),(q.pos,f.encode n f.width)]

private def window (src : ByteArray) (f : Format) (a : Area) : Option (Window src f a) := do
  let b := a.bytes src
  let ws ← (wordsIn f b).toOption
  let xs := ws.dropLast
  let (_,term) ← ws.getLast?
  let i := xs.findIdx (fun r => r.1 == 1)
  let (_,old) ← xs[i]?
  let before := xs.take i; let after := xs.drop (i+1)
  let active := before++(1,old)::after
  let left := b.extract 0 (i*(2*f.width))
  let was := b.extract (left.size+f.width) (left.size+2*f.width)
  let tail := b.extract (left.size+2*f.width) b.size
  let slots := b.size/(2*f.width)
  let ⟨room⟩ ← verified (a.stop ≤ src.size)
  let ⟨table⟩ ← verified (b = (left++f.encode 1 f.width)++was++tail)
  let ⟨start⟩ ← verified (left.size = before.length*(2*f.width))
  let ⟨width⟩ ← verified (was.size = f.width)
  let ⟨whole⟩ ← verified (b.size = slots*(2*f.width))
  let ⟨capacity⟩ ← verified (active.length < slots)
  let ⟨live⟩ ← verified (∀ r ∈ active, r.1 ≠ 0)
  let ⟨cells⟩ ← verified (∀ j ∈ List.range active.length, (cellAt f b j).toOption = active[j]?)
  let ⟨stopped⟩ ← verified ((cellAt f b active.length).toOption = some (0,term))
  return ⟨left,was,tail,before,after,old,term,slots,room,table,start,width,whole,capacity,live,
    fun j hj => okOfSome ((cells j (List.mem_range.mpr hj)).trans (List.getElem?_eq_getElem (l := active) hj)),okOfSome stopped⟩

/-- Both images are determined by the original directory. The references identify the version filename. -/
structure Selection (src : ByteArray) where
  tables : Section.Table × Section.Table
  f : Format
  dyn : Entry
  str : Entry
  load : Entry
  p : Row
  l : Row
  q : Window src f dyn.file
  pos : Nat
  v : ByteArray
  n : Nat
  refs : List Reference
  readRefs : Image.references (Fit.Local.inFile (shape tables f dyn str load p l (q.active q.old)) src) src = .ok refs
  only : ∀ r ∈ q.before++q.after, r.1 ≠ 1
  input : image src = .ok (Fit.Local.inFile (shape tables f dyn str load p l (q.active q.old)) src)
  output : image (emit src (assignment q pos v n)) =
    .ok (Fit.Local.inFile (shape tables f dyn str load p l (q.active n)) src)

def original (src desired : ByteArray) : Option (Selection src) := do
  let ⟨tabs,hd⟩ ← (witness (readDirectory src)).toOption
  let ⟨(f,dyn,str),ho⟩ ← (witness ((geometryOwners tabs).run.run src)).toOption
  let q ← window src f dyn.file
  let pool := str.file.bytes src
  let old ← (StringPool.lookup pool q.old).toOption
  let ⟨_,only⟩ ← verified (old ≠ desired ∧ ∀ r ∈ q.before++q.after, r.1 ≠ 1)
  let n ← ((atIndex pool desired q.old) <|> stored pool desired).map Subtype.val
  let ⟨p,hp⟩ ← (witness (unique ((q.active q.old).filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB")).toOption
  let ⟨l,hl⟩ ← (witness (unique ((q.active q.old).filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ")).toOption
  let ⟨load,hload⟩ ← (witness ((geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run.run src)).toOption
  let orig := Fit.Local.inFile (shape tabs f dyn str load p l (q.active q.old)) src
  let ⟨refs,readRefs⟩ ← (witness (Image.references orig src)).toOption
  let [ver] := refs.filter (fun r => Operand.role (Reference.toOperand r) == .versionFile && Reference.name r == old) | none
  let vf := Reference.toOperand ver
  guard (Operand.width vf == 4 && n < 256^4 && ((atIndex pool desired (Operand.index vf)) <|> stored pool desired).map Subtype.val == some n)
  let pos := Operand.offset (Reference.toOperand ver)
  let v := f.encode n 4
  let ws := assignment q pos v n
  let ⟨bounds⟩ ← verified (n < 256^f.width ∧ pos+v.size ≤ src.size ∧ q.pos+(f.encode n f.width).size ≤ src.size)
  let ⟨free⟩ ← verified (directoryFree src pos v.size ∧ directoryFree src q.pos (f.encode n f.width).size)
  let ⟨keep⟩ ← verified (preserves src [dyn.file] [(pos,v)] ∧ preserves src [str.file] ws ∧ str.file.stop ≤ src.size)
  let ⟨traces⟩ ← verified (Fit.Local.permits (geometryOwners tabs).run src ws ∧ Fit.Local.permits (geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run src ws)
  have dir := (dirs pos q.pos v (f.encode n f.width) bounds.2.1 bounds.2.2 free.1 free.2).trans hd
  have ptr := (q.unchangedOwners n q.old 5 (by decide)) ▸ hp
  have len := (q.unchangedOwners n q.old 10 (by decide)) ▸ hl
  have before := fromStages ho q.read hp hl hload
  have after := fromStages ((Fit.Local.same _ _ _ traces.1).trans ho)
    (q.written pos v n bounds.1 keep.1) ptr len ((Fit.Local.same _ _ _ traces.2).trans hload)
  have held := OldStorage.emit_keeps src ws [str.file] str.file keep.2.1 (by simp) keep.2.2
  return ⟨tabs,f,dyn,str,load,p,l,q,pos,v,n,refs,readRefs,only,by
    simp only [image,hd,before,bind,Except.bind,pure,Except.pure,Fit.Local.inFile],by
    change image (emit src ws) = _
    change readDirectory (emit src ws) = _ at dir
    change (geometryQuery tabs).run.run (emit src ws) = _ at after
    simp only [image,dir,after,bind,Except.bind,pure,Except.pure,Fit.Local.inFile,shape,held]⟩

end NeededGeometry
