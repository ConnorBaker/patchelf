import SourceReaders
import Named
open Editor Header Dynamic Wheel FileReading Acquisition Fit.Named
open private withNamedInput require from Editor.Dynamic
open private format_head from Named
namespace ReaderEquality
def namedProject (src : ByteArray) (ws : Writes) : Option (PathInput src ws) := do
  let v := View.schedule src ws
  let ⟨scope,scopeAt⟩ ← acquire (Projected.scopeAt v)
  let ⟨dyn,hd⟩ ← acquire (namedIn scope ".dynamic")
  let ⟨str,ht⟩ ← acquire (namedIn scope ".dynstr")
  let pool := v.read str.file.pos str.file.stop
  let fmt := format (v.read 0 64)
  let ⟨data,db,sb,endByte,aligned⟩ ← verified (dyn.kind ≠ 8 ∧ dyn.file.stop ≤ v.size ∧ str.file.stop ≤ v.size ∧
    pool[pool.size-1]? = some 0 ∧ dyn.file.pos % fmt.width = 0)
  let ⟨rs,hrows⟩ ← acquire (queryWords fmt (v.read dyn.file.pos dyn.file.stop))
  return ⟨dyn,str,pool,rs,by simp only [pool,v,View.schedule_eq]; rfl, fmt,
    by simp only [fmt,v,View.schedule_eq]; exact format_head _,fun noBits use => by
    simp only [v,View.schedule_eq,ReaderEquality.scope] at scopeAt
    simp only [pool,fmt,v,View.schedule_eq,View.source] at db sb endByte aligned hrows ⊢
    simp [-ByteArray.size_extract,withNamedInput,scopeAt,hd,data,ht,Area.bytes,db,sb,aligned,endByte,format_head (emit src ws),hrows,
      require,bind,Except.bind,pure,Except.pure]⟩

theorem named (src ws) : namedProject src ws = Fit.Named.project src ws := rfl
end ReaderEquality
