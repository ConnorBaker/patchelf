import Changed
open private atIndex stored from Editor.StringPool
open Editor Editor.Dynamic Editor.Header Acquisition
open private Image Image.pool Image.references Row Row.tag Operand Operand.offset Operand.index Operand.width Operand.role Reference Reference.name Reference.toOperand
  geometryLoad geometryOwners image unique from Editor.Dynamic
namespace NeededGeometry
private def test (p : Prop) [Decidable p] := if h : p then some (PLift.up h) else none
private theorem ok {x : Except String α} {y} (h : x.toOption = some y) : x = .ok y := by cases x <;> simp_all [Except.toOption]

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
  let ⟨room⟩ ← test (a.stop ≤ src.size)
  let ⟨table⟩ ← test (b = (left++f.encode 1 f.width)++was++tail)
  let ⟨start⟩ ← test (left.size = before.length*(2*f.width))
  let ⟨width⟩ ← test (was.size = f.width)
  let ⟨whole⟩ ← test (b.size = slots*(2*f.width))
  let ⟨capacity⟩ ← test (active.length < slots)
  let ⟨live⟩ ← test (∀ r ∈ active, r.1 ≠ 0)
  let ⟨cells⟩ ← test (∀ j ∈ List.range active.length, (cellAt f b j).toOption = active[j]?)
  let ⟨stopped⟩ ← test ((cellAt f b active.length).toOption = some (0,term))
  return ⟨left,was,tail,before,after,old,term,slots,room,table,start,width,whole,capacity,live,
    fun j hj => ok ((cells j (List.mem_range.mpr hj)).trans (List.getElem?_eq_getElem (l := active) hj)),ok stopped⟩

structure Example (src : ByteArray) where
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
  condition : Source src tables f dyn str load p l q pos v n

def original (src desired : ByteArray) : Option (Example src) := do
  let ⟨tabs,hd⟩ ← (witness (readDirectory src)).toOption
  let ⟨(f,dyn,str),ho⟩ ← (witness ((geometryOwners tabs).run.run src)).toOption
  let q ← window src f dyn.file
  let pool := str.file.bytes src
  let old ← (StringPool.lookup pool q.old).toOption
  guard (old != desired && (q.before++q.after).all (fun r => r.1 != 1))
  let n ← ((atIndex pool desired q.old) <|> stored pool desired).map Subtype.val
  let ⟨p,hp⟩ ← (witness (unique ((q.active q.old).filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB")).toOption
  let ⟨l,hl⟩ ← (witness (unique ((q.active q.old).filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ")).toOption
  let ⟨load,hload⟩ ← (witness ((geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run.run src)).toOption
  let orig := Fit.Local.inFile (shape tabs f dyn str load p l (q.active q.old)) src
  let refs ← (Image.references orig src).toOption
  let [ver] := refs.filter (fun r => Operand.role (Reference.toOperand r) == .versionFile && Reference.name r == old) | none
  let vf := Reference.toOperand ver
  guard (Operand.width vf == 4 && n < 256^4 && ((atIndex pool desired (Operand.index vf)) <|> stored pool desired).map Subtype.val == some n)
  let pos := Operand.offset (Reference.toOperand ver)
  let v := f.encode n 4
  let ws := assignment q pos v n
  let ⟨bounds⟩ ← test (n < 256^f.width ∧ pos+v.size ≤ src.size ∧ q.pos+(f.encode n f.width).size ≤ src.size)
  let ⟨free⟩ ← test (directoryFree src pos v.size ∧ directoryFree src q.pos (f.encode n f.width).size)
  let ⟨keep⟩ ← test (preserves src [dyn.file] [(pos,v)] ∧ preserves src [str.file] ws ∧ str.file.stop ≤ src.size)
  let ⟨traces⟩ ← test (Fit.Local.permits (geometryOwners tabs).run src ws ∧ Fit.Local.permits (geometryLoad tabs ⟨0,f.headerSize⟩ dyn str p l).run src ws)
  return ⟨tabs,f,dyn,str,load,p,l,q,pos,v,n,hd,ho,hp,hl,hload,bounds.1,bounds.2.1,bounds.2.2,free.1,free.2,keep.1,keep.2.1,keep.2.2,traces.1,traces.2⟩
end NeededGeometry
