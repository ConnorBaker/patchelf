import Named
import VersionFields
open Editor Header Dynamic FileReading
open private Image Image.names Image.dynamic Image.strtab Image.active Image.pool image stringTag Row.tag Row.value
  withPath withNamedInput readPath require from Editor.Dynamic
deriving instance DecidableEq for Area, Entry
namespace FitPath
def namesAfter (ns : Names) (path : ByteArray) : Names := ns.map fun (t,s) => (t,if t == 29 then path else s)
def FreshNames (src : ByteArray) (ns : Names) (path : ByteArray) : Prop :=
  Dynamic.read src = .ok ns ∧ pathNames? src = .ok (some ns) ∧ printPath? src = .ok (some path)

/-- Frame the original owners and numeric rows, then interpret the elected pool. -/
def fittingNames (src raw : ByteArray) (i : Nat) (g : Image) (ns : Names) (path : ByteArray)
    (room : i+raw.size ≤ src.size) (free : directoryFree src i raw.size = true)
    (fresh : image (emit src [(i,raw)]) = .ok (Fit.Local.inFile g (emit src [(i,raw)]))) :
    Option (PLift (FreshNames (emit src [(i,raw)]) ns path)) := do
  let ws := [(i,raw)]
  let out := emit src ws
  let dyn := Image.dynamic g
  let st := Image.strtab g
  let ⟨tab,rows⟩ ← (witness (Section.rows src false)).toOption
  let ⟨sh,names⟩ ← (witness (Section.stringTable (src.extract 0 64) tab.2)).toOption
  let scope := (tab.2,sh.file.bytes src)
  let ⟨d,hd⟩ ← (witness (namedIn scope ".dynamic")).toOption
  let ⟨t,ht⟩ ← (witness (namedIn scope ".dynstr")).toOption
  let ⟨dEq,tEq,bounds,dr,sr,k,align,kept⟩ ← verified (d = dyn ∧ t = st ∧ sh.file.stop ≤ src.size ∧
    dyn.file.stop ≤ src.size ∧ st.file.stop ≤ src.size ∧ dyn.kind ≠ 8 ∧ dyn.file.pos % (format src).width = 0 ∧
    preserves src [sh.file,dyn.file] ws = true)
  let same (a) (member : a ∈ [sh.file,dyn.file]) (bound : a.stop ≤ src.size) :=
    OldStorage.emit_keeps src ws _ a kept member bound
  have ⟨scopeAt,fmt,size⟩ := Fit.Named.frames src raw i tab sh room free rows names (same sh.file (by simp) bounds)
  let pool := Fit.projected src ws st.file
  have bytes : (Image.strtab g).file.bytes out = pool := Fit.window src ws st.file sr
  let ⟨rs,words⟩ ← (witness (queryWords (format src) (dyn.file.bytes src))).toOption
  let ⟨endByte,seen,roles⟩ ← verified (pool[pool.size-1]? = some 0 ∧
    (readPath pool rs).toOption = some path ∧
    ((Image.active g).filter (fun r => stringTag (Row.tag r)) |>.mapM (m := Except String)
      (fun r => do return (Row.tag r,← StringPool.lookup pool (Row.value r)))).toOption = some ns)
  have found : Dynamic.read out = .ok ns := by
    unfold Dynamic.read
    rw [fresh]
    change Image.names (Fit.Local.inFile g out) = _
    simpa only [Image.names,Fit.Local.inFile,bytes] using okOfSome roles
  have ⟨both,printed⟩ := Fit.Named.both false out (Fit.Local.inFile g out) path ns fresh found (by
    intro α use
    have dw : dyn.file.bytes out = dyn.file.bytes src := same _ (by simp) dr
    have sc : namedScope out = .ok scope := scopeAt
    have dynAt := hd.trans (congrArg Except.ok dEq)
    have strAt := ht.trans (congrArg Except.ok tEq)
    have bys : st.file.bytes out = pool := bytes
    have ar : dyn.file.pos % (format out).width = 0 := by rw [fmt];exact align
    have rowsAt : queryWords (format out) (dyn.file.bytes out) = .ok rs := by rw [fmt,dw];exact words
    have dr' : dyn.file.stop ≤ out.size := size ▸ dr
    have sr' : st.file.stop ≤ out.size := size ▸ sr
    simp [withPath,withNamedInput,sc,dynAt,k,strAt,sr',bys,endByte,dr',ar,rowsAt,okOfSome seen,require,
      bind,Except.bind,pure,Except.pure]
    rfl)
  return ⟨found,both,printed⟩
end FitPath
