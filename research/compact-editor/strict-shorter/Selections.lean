import Acquire
import Editor.Section
open Editor Header
namespace Editor.Source

deriving instance DecidableEq for Header.Area
deriving instance DecidableEq for Header.Entry
def frozen (src : ByteArray) (ws : Writes) (a : Area) : Except String (PLift
    ((emit src ws).size = src.size ∧ a.bytes (emit src ws) = a.bytes src)) := do
  let ⟨raw,h⟩ ← MonadAttach.attach (m := ExceptT String Id) (span src ws a)
  if keep : raw = a.bytes src then
    have sr := span_ok _ _ _ h
    return ⟨sr.1,sr.2.trans keep⟩
  throw "original reader overlaps a changed field"

def rows (src : ByteArray) (ws : Writes) (program : Bool) (pred : Section.Table) :
    Except String (PLift (Section.rows (emit src ws) program = .ok pred)) := do
  let head := src.extract 0 64
  let ⟨size,bytes⟩ ← frozen src ws ⟨0,64⟩
  let ⟨_,chk⟩ ← MonadAttach.attach (m := ExceptT String Id) (check head)
  if id : head[4]? == some 2 && head[5]? == some 1 then
    let ⟨t,ht⟩ ← MonadAttach.attach (m := ExceptT String Id) (tableSpec head program)
    if g : t.stride == (if program then 56 else 64) && t.count > 0 && t.pos+t.stride*t.count ≤ src.size then
      let ⟨r,⟨hr⟩⟩ ← tableFacts src ws t program pred.2
      if eq : r = pred then
        return ⟨by
          change (emit src ws).extract 0 64 = head at bytes
          change check head = .ok () at chk
          change tableSpec head program = .ok t at ht
          simp [Section.rows,bytes,chk,id,Header.table,ht,size,g,hr,eq,bind,Except.bind,pure,Except.pure]⟩
  throw "unsupported original header geometry"

def site (src : ByteArray) (ws : Writes) (t : Section.Table) (rows : Section.rows (emit src ws) false = .ok t)
    (names : Area) (wanted : Entry) : Except String (PLift (Section.site (emit src ws) ".interp".toUTF8 = .ok ⟨t,names,wanted⟩)) := do
  let ⟨_,head⟩ ← frozen src ws ⟨0,64⟩
  let ⟨_,bytes⟩ ← frozen src ws names
  let ⟨n,hn⟩ ← MonadAttach.attach (m := ExceptT String Id) (Section.nameArea (src.extract 0 64) t)
  let ⟨s,hs⟩ ← MonadAttach.attach (m := ExceptT String Id) (Section.findNamed ".interp".toUTF8 t (names.bytes src))
  if h : n = names ∧ s = wanted then
    return ⟨by
      change (emit src ws).extract 0 64 = src.extract 0 64 at head
      change Section.nameArea _ _ = .ok n at hn
      change Section.findNamed _ _ _ = .ok s at hs
      simp only [Section.site,rows,head,hn,h.1,bytes,hs,h.2,bind,Except.bind,pure,Except.pure]⟩
  throw "original section selector would change"
end Editor.Source
