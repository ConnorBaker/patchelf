import FittingNames
import WheelStage
open Editor Header Dynamic FileReading Wheel
open private Image Image.ps Image.ss Image.dynamic Image.load Image.strtab Image.pool Image.active Image.meanings Image.addressed Image.names
  Image.references Image.dynamicObjects Row.tag Row.value Row
  image readings compactFiltered keepDynamicObjects rowPermission sourcePages hasProgram readPath from Editor.Dynamic
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false
namespace PathRemoval
private abbrev tags (ns : Names) := ns.filter (fun r => r.1 == 15 || r.1 == 29)

structure Plan (src : ByteArray) where
  atOffset : Nat
  bytes : ByteArray
  oldPool : Entry
  changed : emit src [(atOffset,bytes)] ≠ src
  result : remove src true [] = .ok (emit src [(atOffset,bytes)])
  named : ∃ ns, pathNames? (emit src [(atOffset,bytes)]) = .ok (some ns) ∧ tags ns = []
  uncached : cacheMarker src = false
  original : Section.namedEntry src ".dynstr".toByteArray = .ok oldPool
  kept : oldPool.file.bytes (emit src [(atOffset,bytes)]) = oldPool.file.bytes src

def objectValues (b : ByteArray) := image b >>= (Image.dynamicObjects · b)

def retained (src : ByteArray) : Option {p : Plan src //
    objectValues src = objectValues (emit src [(p.atOffset,p.bytes)])} := do
  let ⟨v,input⟩ ← acquire (image src)
  let ⟨es,old⟩ ← acquire (Image.meanings v src)
  let ⟨refs,refRead⟩ ← acquire (Image.references v src)
  let filtered := removeEntries true [] es
  let ⟨delta,cache,program,flags⟩ ← verified (filtered ≠ es ∧ cacheMarker src = false ∧
    hasProgram (Image.ps v) = true ∧ ((Image.active v).zip (Image.active v).tail).any (fun (a,b) => Row.tag a == 0x6ffffdfd && Row.tag b == 0x6ffffdfd) = false)
  let f := format src
  let a := (Image.dynamic v).file
  let ⟨terminal,stop⟩ ← acquire (cellAt f (a.bytes src) es.length)
  let rows := (Image.addressed v src true filtered).map fun (t,i,_) => (t,i)
  let raw := compactBytes f rows terminal.2 es.length
  let ws := [(a.pos,raw)]
  let out := emit src ws
  let ⟨(),perm⟩ ← acquire (rowPermission src (Image.ps v) (Image.ss v) (Image.dynamic v) ((Image.active v).map fun r => (Row.tag r,Row.value r)) rows ws
    (some (sourcePages (Image.ps v) (some ((Image.strtab v),(Image.load v).info)))) "relocation or retained reader refers to compacted DYNAMIC storage" true)
  let ⟨fresh,geom⟩ ← predicted src ws
  let ⟨valuesOpt⟩ ← verified ((Image.meanings fresh out).toOption = some filtered)
  have values := okOfSome valuesOpt
  have reimage : image out = .ok fresh := geom
  have changed : out ≠ src := by
    intro same
    have hv : fresh = v := Except.ok.inj ((same ▸ reimage).symm.trans input)
    exact delta (Except.ok.inj ((same ▸ hv ▸ values).symm.trans old))
  let ⟨(rs,os),references,wanted,objs,seen,objects⟩ ← readWrites src ws v fresh ((readings refs).filter (keepName true []))
  have compact : compactFiltered v src es.length filtered = .ok ⟨out,fresh,geom⟩ := by
    simp only [compactFiltered,flags,Bool.not_false,require,ite_true,pure,Except.pure,bind,Except.bind]
    dsimp only [f,a] at stop
    rw [stop]
    dsimp only [out,ws,emit,raw,rows,f,a,List.foldl_cons,List.foldl_nil] at geom objects perm ⊢
    simp only [witness_ok geom,objects,perm]
  have result : remove src true [] = .ok out := by
    change Image.references fresh out = .ok rs at references
    change readings rs = _ at wanted
    change removeEntries true [] es ≠ es at delta
    change compactFiltered v src es.length (removeEntries true [] es) = _ at compact
    change Image.meanings fresh out = .ok (removeEntries true [] es) at values
    simp [remove,removeChecked,witness_ok input,witness_ok old,witness_ok refRead,
      delta,cache,program,compact,witness_ok values,witness_ok references,wanted,require,bind,Except.bind,pure,Except.pure]
    rfl
  let ⟨ns,_⟩ ← acquire (Image.names fresh)
  let ⟨noTags⟩ ← verified (tags ns = [])
  let ⟨_,after,_⟩ ← FitPath.fittingNames src ws fresh ns .empty geom
  let ⟨pool,original⟩ ← acquire (Section.namedEntry src ".dynstr".toByteArray)
  let ⟨held,room⟩ ← verified (preserves src [pool.file] ws = true ∧ pool.file.stop ≤ src.size)
  return ⟨⟨a.pos,raw,pool,changed,result,⟨ns,after,noTags⟩,cache,original,OldStorage.emit_keeps src ws _ _ held (by simp) room⟩,by
    change objectValues src = objectValues out
    simpa [objectValues,input,reimage,objs,bind,Except.bind] using seen.symm⟩

def construct (src : ByteArray) : Option (Plan src) := (retained src).map Subtype.val
end PathRemoval
