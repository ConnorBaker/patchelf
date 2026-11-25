import ForcedGeometry
import Roster

open Editor Header Dynamic FileReading
open private Row Row.tag locatedRows rowsAt Image Image.ss Image.strtab Image.pool Image.dynamic
  unique geometryLoad geometryOwners geometryQuery imageAt image prefix_size Reference readings Image.references
  Image.operands Image.operandQuery Image.keptOperands Image.objectValues Image.dynamicObjects keepDynamicObjects require from Editor.Dynamic
open private prefix_frame write_middle from Editor.DynamicPrefixProof

namespace NamedGeometry

def writes (q : SourceCut src) (index : Nat) : Writes :=
  [((q.pre++q.left).size,prefixBytes (format src) [(29,index)] q.suffix)]

private theorem width (q : SourceCut src) (index : Nat) :
    (prefixBytes (format src) [(29,index)] q.suffix).size = (q.suffix++q.spare).size := by
  rw [prefix_size,ByteArray.size_append,q.vacancy]; simp [Nat.add_comm]

theorem emitted (q : SourceCut src) (index : Nat) : emit src (writes q index) = q.output (29,index) := by
  let raw := prefixBytes (format src) [(29,index)] q.suffix
  change raw.copySlice 0 src _ _ = _
  exact (congrArg (fun b => raw.copySlice 0 b (q.pre++q.left).size raw.size) q.file).trans
    (write_middle _ _ _ _ (width q index))

deriving instance DecidableEq for Area, Entry, Format

/-- Replay the owner and load queries solely on the original; locate the shifted rows
    from the new ordinal sequence and do not read bytes from the proposed file. -/
def certify (q : SourceCut src) (index : Nat) : Option (ForcedGeometry.Changed src (writes q index)) := do
  let ⟨before,hb⟩ ← (witness (image src)).toOption
  let ⟨tabs,hd⟩ ← (witness (readDirectory src)).toOption
  let ⟨(f,dyn,str),ho⟩ ← (witness ((geometryOwners tabs).run.run src)).toOption
  let ws := writes q index
  let ⟨fmt,source,ss,od,os,fit⟩ ← verified (f = format src ∧ dyn = q.site.entry ∧ tabs.2.2 = Image.ss before ∧
    dyn = Image.dynamic before ∧ str = Image.strtab before ∧ index < 256^(format src).width)
  let rs := q.xs ++ (29,index)::q.ys
  let active := locatedRows f dyn.file rs.dropLast
  let ⟨p,hp⟩ ← (witness (unique (active.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB")).toOption
  let ⟨l,hl⟩ ← (witness (unique (active.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ")).toOption
  let ⟨load,hloc⟩ ← (witness ((geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run.run src)).toOption
  let ⟨p1,p2,apart⟩ ← verified (Fit.Local.permits (geometryOwners tabs).run src ws ∧
    Fit.Local.permits (geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run src ws ∧
    (str.file.stop ≤ (q.pre++q.left).size ∨ (q.pre++q.left).size+(q.suffix++q.spare).size ≤ str.file.pos))
  let out := emit src ws
  have put : out = q.output (29,index) := emitted q index
  have read := prefix_frame (q.pre++q.left) (q.suffix++q.spare) _ (q.tail++q.post) q.site q.table (width q index) (q.file ▸ q.free)
    (q.file ▸ q.named) (q.file ▸ q.mapped) q.apart
  have words := (q.insert (29,index) (by change (29 : Nat) ≠ 0; decide)
    (by have h := word_bound (format src); change 29 < _; omega) fit).2.1
  have cells : rowsAt f dyn.file (dyn.file.bytes out) = .ok active := by
    change prefixSite (q.output (29,index)) = _ ∧ format (q.output (29,index)) = _ at read
    rw [←q.file] at read
    simp only [prefixWords,read.1,read.2,bind,Except.bind] at words
    simp only [rowsAt,put,fmt,source,words,bind,Except.bind,pure,Except.pure,active,rs]
  have head := (directoryFrame false (q.pre++q.left) (q.suffix++q.spare) _ (q.tail++q.post) (width q index) (q.file ▸ q.free)).trans
    (congrArg readDirectory (show View.source ((q.pre++q.left)++(q.suffix++q.spare)++(q.tail++q.post)) = View.source src by rw [←q.file]))
  have geom := NeededGeometry.fromStages ((Fit.Local.same _ _ _ p1).trans ho) cells hp hl
    ((Fit.Local.same _ _ _ p2).trans hloc)
  let fresh := Fit.Local.inFile (NeededGeometry.shape tabs f dyn str load p l active) src
  have pool : str.file.bytes out = str.file.bytes src := by
    rw [put]
    exact (str.file.bytes_replace _ _ _ _ (width q index) apart).trans (congrArg str.file.bytes q.file.symm)
  have updated : image out = .ok fresh := by
    change readDirectory (q.output (29,index)) = readDirectory src at head
    rw [←put,hd] at head
    change (geometryQuery tabs).run.run out = .ok (NeededGeometry.shape tabs f dyn str load p l active) at geom
    simp only [image,imageAt,View.area_source,head,geom,bind,Except.bind,pure,Except.pure]
    change Except.ok (Fit.Local.inFile (NeededGeometry.shape tabs f dyn str load p l active) out) = _
    simp only [fresh,Fit.Local.inFile,NeededGeometry.shape,pool]
  return ⟨before,fresh,hb,updated,ss,od,os,by change str.file.bytes src = _; rw [←os]; exact pool.symm⟩

structure Roster (q : SourceCut src) (index : Nat) (path : ByteArray)
    (g : ForcedGeometry.Changed src (writes q index)) where
  (before after : List Reference)
  old : Image.references g.before src = .ok before
  fresh : Image.references g.after (q.output (29,index)) = .ok after
  objects : keepDynamicObjects g.before g.after src (q.output (29,index)) = .ok ()
  names : readings after = insertedNames false 29 [path] (readings before)
  retained : Image.keptOperands g.after 1 false = Image.keptOperands g.before 0 false

/-- Dynamic references come from the predicted rows. Symbol and version references
    and embedded objects read the original file wherever the single write is harmless. -/
def observeCut (q : SourceCut src) (index : Nat) (path : ByteArray)
    (g : ForcedGeometry.Changed src (writes q index)) : Option (Roster q index path g) := do
  let ws := writes q index
  let query := (Image.operandQuery g.after src.size).run
  let ⟨rs,old⟩ ← Wheel.acquire (Image.references g.before src)
  let ⟨ops,elected⟩ ← Wheel.acquire (query.run src)
  let ⟨obj,objs⟩ ← Wheel.acquire (Image.dynamicObjects g.before src)
  let ⟨safe,seen,retained⟩ ← verified (Fit.Local.permits query src ws ∧
    Fit.Local.permits (Image.objectValues g.before).run src ws ∧
    Image.keptOperands g.after 1 false = Image.keptOperands g.before 0 false)
  have eqSize : (q.output (29,index)).size = src.size := by
    apply Eq.trans _ (congrArg ByteArray.size q.file.symm)
    simp only [SourceCut.output,ByteArray.size_append,width]
  have newOps : Image.operands g.after (q.output (29,index)) = .ok ops := by
    unfold Image.operands
    rw [eqSize,←emitted q index]
    exact (Fit.Local.same _ _ _ safe).trans elected
  let ⟨again,fresh,names⟩ ← Fit.referencesAt (Image.pool g.after) ops (insertedNames false 29 [path] (readings rs)) newOps rfl
  have objEq : Image.objectValues g.after = Image.objectValues g.before := by
    simp only [Image.objectValues,g.sections,g.owner]
  have objOut : Image.dynamicObjects g.after (q.output (29,index)) = .ok obj := by
    rw [Image.dynamicObjects,objEq,←emitted q index]
    exact (Fit.Local.same _ _ _ seen).trans objs
  have kept : keepDynamicObjects g.before g.after src (q.output (29,index)) = .ok () := by
    unfold keepDynamicObjects
    split
    · rfl
    · simp only [objs,objOut,beq_self_eq_true,require,ite_true,pure,Except.pure,bind,Except.bind]
  return ⟨rs,again,old,fresh,kept,names,retained⟩

end NamedGeometry
#print axioms NamedGeometry.certify
#print axioms NamedGeometry.observeCut
