import SourceFile
import Named

/-! Compute each numeric field from source bytes and ordered writes. Version record links elect the four-byte fields. -/

open Editor Header Versions Acquisition FileReading
open private readWrite grows from Frame

namespace BeforeFit

def paint (ws : Writes) (i : Nat) (old : UInt8) := ws.foldl (init := old) fun val (p,b) =>
  if p ≤ i ∧ i < p+b.size then b[i-p]! else val

private theorem entry (src : ByteArray) (ws : Writes) (i : Nat) (hi : i < src.size) :
    (emit src ws)[i]! = paint ws i src[i]! := by
  induction ws generalizing src with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨p,raw⟩ := w
    let b := raw.copySlice 0 src p raw.size
    have fits : i < b.size := Nat.lt_of_lt_of_le hi (grows src raw p)
    change (emit b rest)[i]! = _
    rw [ih b fits]
    simp only [paint,List.foldl_cons]
    congr 1
    rw [getElem!_pos b i fits,readWrite _ _ _ _ hi]
    split
    · rw [getElem!_pos raw (i-p) (by omega)]
    · rw [getElem!_pos src i hi]

def projected (src : ByteArray) (ws : Writes) (a : Area) : ByteArray :=
  ⟨Array.ofFn fun j : Fin a.len => paint ws (a.pos+j) src[a.pos+j]!⟩

theorem emit_grows (src : ByteArray) (ws : Writes) : src.size ≤ (emit src ws).size := by
  induction ws generalizing src with
  | nil => exact Nat.le_refl _
  | cons w ws ih => exact Nat.le_trans (grows src w.2 w.1) (ih _)

theorem window (src : ByteArray) (ws : Writes) (a : Area) (room : a.stop ≤ src.size) :
    a.bytes (emit src ws) = projected src ws a := by
  have outRoom := Nat.le_trans room (emit_grows src ws)
  change a.pos + a.len ≤ (emit src ws).size at outRoom
  apply ByteArray.ext
  apply Array.ext
  · change (a.bytes _).size = _
    simp [projected,Area.bytes,ByteArray.size_extract,Nat.min_eq_left outRoom,Area.stop]
  · intro j hj hj'
    have inwin : j < a.len := by simpa [projected] using hj'
    have pos : a.pos+j < src.size := by unfold Area.stop at room; omega
    have final := entry src ws (a.pos+j) pos
    rw [getElem!_pos (emit src ws) (a.pos+j) (Nat.lt_of_lt_of_le pos (emit_grows src ws))] at final
    simpa [projected,Area.bytes,ByteArray.getElem_eq_getElem_data] using final

end BeforeFit

namespace BeforeVersion

def filled (src : ByteArray) (ws : Writes) (f : Format) (ss : List (Named Unit)) : Except String (List (Named Nat)) :=
  ss.mapM fun s => do return (s.1,s.2.1,←f.read (BeforeFit.projected src ws ⟨s.2.1,4⟩) 0 4)

/-- The source section's real structural query supplies the offsets. Each value can
    change independently, even when the ordered assignments extend the file. -/
theorem fromSites (src : ByteArray) (ws : Writes) (f : Format) (p size n : Nat) (d : Bool)
    (ss : List (Named Unit)) (elected : (sites f src.size p size n d).run.run src = .ok ss)
    (room : p + size ≤ src.size) (safe : Fit.Local.permits (sites f src.size p size n d).run src ws = true)
    (fits : ∀ s ∈ ss, s.2.1+4 ≤ src.size) :
    eval (emit src ws) (wordQuery f (emit src ws).size p size n d) = filled src ws f ss := by
  let out := emit src ws
  have longer : p+size ≤ out.size := Nat.le_trans room (BeforeFit.emit_grows src ws)
  have param : sites f out.size p size n d = sites f src.size p size n d := by
    simp only [sites,layout,Nat.not_lt_of_ge room,Nat.not_lt_of_ge longer,ite_false]
  have election := (Fit.Local.same _ _ _ safe).trans elected
  change eval out (wordQuery ..) = _
  unfold wordQuery; rw [evalBind,param]
  change ((sites f src.size p size n d).run.run out >>= _) = _
  rw [election,okBind]
  let g (s : Named Unit) : Reading (Named Nat) := do return (s.1,s.2.1,←field f s.2.1 4)
  let h (s : Named Unit) : Except String (Named Nat) := do return (s.1,s.2.1,←f.read (BeforeFit.projected src ws ⟨s.2.1,4⟩) 0 4)
  have each (s : Named Unit) (bound : s.2.1+4 ≤ src.size) : eval out (g s) = h s := by
    have win := BeforeFit.window src ws (⟨s.2.1,4⟩ : Area) bound
    have scalar : eval out (field f s.2.1 4) = f.read (BeforeFit.projected src ws ⟨s.2.1,4⟩) 0 4 := by
      rw [←win]; unfold field; rw [evalBind]
      change eval out (liftExcept (f.read ((⟨s.2.1,4⟩ : Area).bytes out) 0 4)) = f.read ((⟨s.2.1,4⟩ : Area).bytes out) 0 4
      cases f.read ((⟨s.2.1,4⟩ : Area).bytes out) 0 4 <;> rfl
    simp only [g,h,evalBind,scalar,evalPure]; rfl
  have loop (xs : List (Named Unit)) (acc : List (Named Nat)) (bounded : ∀ x ∈ xs, x.2.1+4 ≤ src.size) :
      eval out (List.mapM.loop g xs acc) = List.mapM.loop h xs acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mapM.loop,evalBind,each _ (bounded x List.mem_cons_self)]
      cases h x with
      | error => rfl
      | ok y => exact ih _ (fun s hs => bounded s (List.mem_cons_of_mem _ hs))
  exact loop ss [] fits

end BeforeVersion


open Editor Header Dynamic Acquisition FileReading
open private openDirectory from Editor.Header
open private Image Image.mk Image.ss Image.ps Image.metadata Image.load Image.dynamic Image.pointer Image.length Image.active Image.strtab Image.pool geometryQuery image from Editor.Dynamic
namespace BeforeWheel
open Wheel

private theorem equalSize (src : ByteArray) (ws : Writes)
    (bounded : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) : (emit src ws).size = src.size := by
  induction ws generalizing src with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨p,b⟩ := w
    have fit := bounded (p,b) List.mem_cons_self
    have eq : (b.copySlice 0 src p b.size).size = src.size := by
      simp [ByteArray.copySlice_eq_append, ←ByteArray.size_data] at *
      omega
    change (emit _ rest).size = _
    rw [ih _ (by rw [eq]; exact fun w h => bounded w (List.mem_cons_of_mem _ h)),eq]

/-- Interpret each requested window using the ordered writes at its original offsets. -/
def sparse (src : ByteArray) (ws : Writes) : (q : Query α) → Option {v // q.run (emit src ws) = v}
  | .done x => some ⟨x,rfl⟩
  | .bytes a k => do
    let ⟨fits⟩ ← verified (a.stop ≤ src.size)
    let ⟨x,h⟩ ← sparse src ws (k (BeforeFit.projected src ws a))
    return ⟨x,by simpa only [Query.run,BeforeFit.window src ws a fits] using h⟩

def projectedTable (src : ByteArray) (ws : Writes) (head : ByteArray) (p : Bool)
    (size : (emit src ws).size = src.size) : Option (Witness (table (emit src ws) head p)) := do
  let f := format head
  let ⟨t,spec⟩ ← acquire (tableSpec head p)
  let ⟨stride⟩ ← verified (t.stride == f.stride p)
  let ⟨nonempty⟩ ← verified (0 < t.count)
  let ⟨room⟩ ← verified (t.pos + t.stride*t.count ≤ src.size)
  let a : Area := ⟨t.pos,t.stride*t.count⟩
  let ⟨rows,found⟩ ← acquire (entries f src.size p t (BeforeFit.projected src ws a))
  have win := BeforeFit.window src ws a room
  have actual := win.symm ▸ found
  return ⟨rows,by
    simpa [table,spec,size,f,stride,nonempty,room,bind,Except.bind,Area.bytes,Area.stop,a] using actual⟩

def predicted (src : ByteArray) (ws : Writes) : Option (Witness (image (emit src ws))) := do
  let ⟨bounded⟩ ← verified (∀ w ∈ ws, w.1+w.2.size ≤ src.size)
  have size := equalSize src ws bounded
  let head : Area := ⟨0,64⟩
  let ⟨room⟩ ← verified (64 ≤ src.size)
  let ⟨fixed⟩ ← verified (preserves src [head] ws = true)
  have hdr := OldStorage.emit_keeps src ws [head] head fixed (by simp) room
  let ⟨(),ok⟩ ← acquire (Header.check (head.bytes src))
  let ⟨ph,hp⟩ ← projectedTable src ws (head.bytes src) true size
  let ⟨sh,hs⟩ ← projectedTable src ws (head.bytes src) false size
  let tables := (ph,sh)
  have dir : readDirectory (emit src ws) = .ok tables := by
    change (emit src ws).extract 0 64 = head.bytes src at hdr
    simp [readDirectory,openDirectory,hdr,ok,hp,hs,bind,Except.bind,pure,Except.pure,tables]
  let ⟨.ok g,shape⟩ ← sparse src ws (geometryQuery tables).run | none
  let area := (Image.strtab g).file
  let ⟨fits⟩ ← verified (area.stop ≤ src.size)
  let proposed := Image.mk (Image.ss g) (Image.ps g) (Image.metadata g) (Image.strtab g) (Image.load g) (Image.dynamic g) (Image.pointer g) (Image.length g) (Image.active g) (BeforeFit.projected src ws area)
  have geom : image (emit src ws) = .ok proposed := by
    simp only [image,dir,shape,BeforeFit.window src ws area fits,bind,Except.bind,pure,Except.pure,proposed,area]
  return ⟨proposed,geom⟩

end BeforeWheel


open Editor Header Dynamic Acquisition FileReading
open private Image Image.mk Image.active Image.ps Image.ss Image.dynamic Image.load Image.metadata
  Image.pool Image.pointer Image.length Image.strtab Image.operandTable Image.operandAbi
  Image.symbolOperands Image.versionOperandsAt versionOperands Image.operandQuery Image.dynamicOperands
  Image.operands Image.dynamicObjects Operand Operand.mk from Editor.Dynamic

namespace BeforeWheel
open Wheel
private def emptyPool (v : Image) :=
  Image.mk (Image.ss v) (Image.ps v) (Image.metadata v) (Image.strtab v) (Image.load v)
    (Image.dynamic v) (Image.pointer v) (Image.length v) (Image.active v) .empty

private def held (src : ByteArray) (ws : Writes) (q : Reading α) :
    Option {x : α // eval src q = .ok x ∧ eval (emit src ws) q = .ok x} := do
  let ⟨x,eq⟩ ← (witness (eval src q)).toOption
  let ⟨safe⟩ ← verified (Fit.Local.permits q.run src ws = true)
  return ⟨x,eq,(Fit.Local.same _ _ _ safe).trans eq⟩



/-- Original record links elect the four-byte fields of every provider and auxiliary. -/
def versions (src : ByteArray) (ws : Writes) (v : Image) (head : ByteArray) (kind ptr num : Nat) :
    Option (Witness (eval (emit src ws) (Image.versionOperandsAt v head (emit src ws).size kind ptr num))) := do
  let f := format head
  let ⟨choice,_,sel⟩ ← held src ws (Image.operandTable v head f kind ptr num)
  match hc : choice with
  | none => return ⟨[],by
      simp only [hc] at sel; dsimp only [f] at sel
      simp only [Image.versionOperandsAt,evalBind,sel,okBind,evalPure]⟩
  | some (sec,k) =>
    let defn := kind == 0x6ffffffd
    let q := Versions.sites f src.size sec.file.pos sec.file.len k defn
    let ⟨ss,orig⟩ ← acquire (eval src q)
    let ⟨room⟩ ← verified (sec.file.pos+sec.file.len ≤ src.size)
    let ⟨fits⟩ ← verified (∀ s ∈ ss, s.2.1+4 ≤ src.size)
    let ⟨stable⟩ ← verified (Fit.Local.permits q.run src ws = true)
    let ⟨values,projected⟩ ← acquire (BeforeVersion.filled src ws f ss)
    have found := (BeforeVersion.fromSites src ws f sec.file.pos sec.file.len k defn ss orig room stable fits).trans projected
    return ⟨versionOperands defn values,by
      simp only [hc] at sel; dsimp only [f] at sel
      simp only [Image.versionOperandsAt,evalBind,sel,okBind]
      change (eval _ (Versions.wordQuery ..) >>= _) = _
      rw [found]; rfl⟩

def operands (src : ByteArray) (ws : Writes) (fresh : Image) :
    Option (Witness (Image.operands fresh (emit src ws))) := do
  let v := emptyPool fresh
  let ⟨head,_,h⟩ ← held src ws (fetch ⟨0,64⟩)
  let f := format head
  let ⟨(),_,abi⟩ ← held src ws (Image.operandAbi v head f)
  let ⟨syms,_,hs⟩ ← held src ws (Image.symbolOperands v head f)
  let ⟨_,_,runtime⟩ ← held src ws (Image.operandTable v head f 11 6 11)
  let ⟨vn,hn⟩ ← versions src ws v head 0x6ffffffe 0x6ffffffe 0x6fffffff
  let ⟨vd,hd⟩ ← versions src ws v head 0x6ffffffd 0x6ffffffc 0x6ffffffd
  return ⟨Image.dynamicOperands v f ++ syms ++ vn ++ vd,by
    change eval _ (Image.operandQuery fresh _) = _
    unfold Image.operandQuery
    dsimp only [v,emptyPool,f] at h abi hs runtime hn hd ⊢
    simp only [evalBind,h,okBind,abi,hs,runtime,hn,hd,evalPure]⟩

end BeforeWheel

open Editor Header Dynamic Acquisition FileReading
open private Image Reference Operand Image.ps Image.strtab Image.pool Image.operands Image.references
  Image.dynamicObjects Image.objectValues Image.editReads Reference.name Reference.toOperand Operand.role Operand.index
  Operand.width image readings pathRetirement assign retainIndices hasProgram place keepDynamicObjects windows
  require Reference.mk Operand.mk Operand.offset observedAt from Editor.Dynamic
open private role idx spelling from Resident

namespace BeforeWheel
open Wheel
/-- Predict the two phases from the input, including writes that relocate the
    selected pool. The four-byte version sites are independent of the path tag. -/
def withNames (src : ByteArray) (req : Request)
    (finish : ∀ (resident : Bool) (ws : Writes) (fresh : Image), image (emit src ws) = .ok fresh →
      (Delivered src (emit src ws) req ∧ (resident = true → ∀ page, edit src req page = .ok (emit src ws))) →
      Option α) : Option α := do
  let ⟨v,hv⟩ ← acquire (image src)
  let ⟨rs,hr⟩ ← acquire (Image.references v src)
  let ⟨program⟩ ← verified (hasProgram (Image.ps v) = true)
  let some _ := rs.find? (fun r => (req (role r,spelling r)).2 != spelling r) | none
  let ⟨support,orig⟩ ← acquire (Image.editReads v src rs req)
  let ⟨retired,ret⟩ ← acquire (pathRetirement v src support.2 rs req false)
  let ⟨empty⟩ ← verified (retired = [])
  have retire := ret.trans (congrArg Except.ok empty)
  let ⟨(pool,original),picked⟩ ← acquire (assign (format src) (Image.pool v) rs req false)
  let ⟨absent⟩ ← verified (cacheMarker src = false)
  let ⟨ix,permit⟩ ← acquire (retainIndices src pool support.2 rs req false original)
  let ⟨move,placed⟩ ← acquire (place v src pool none (some support) false)
  let ws := ix ++ move
  let ⟨fresh,geom⟩ ← predicted src ws
  let ⟨stored⟩ ← verified (Image.pool fresh = pool)
  let ⟨ops,ho⟩ ← operands src ws fresh
  let ⟨selected,reread,wanted⟩ ← Fit.referencesAt pool ops ((readings rs).map req) ho stored
  let ⟨os,oldObj⟩ ← acquire (Image.dynamicObjects v src)
  let ⟨after,_,freshObj⟩ ← held src ws (Image.objectValues fresh)
  let ⟨same⟩ ← verified (after = os)
  have obj : Image.dynamicObjects fresh (emit src ws) = .ok os := freshObj.trans (congrArg Except.ok same)
  have keeps : keepDynamicObjects v fresh src (emit src ws) = .ok () := by
    unfold keepDynamicObjects
    split
    · rfl
    · simp only [oldObj,obj,bind,Except.bind,beq_self_eq_true]; rfl
  have execute (page : Option Nat) (placement : place v src pool page (some support) false = .ok move) :
      edit src req page = .ok (emit src ws) := by
    exact Fit.licensedRealization hv hr program orig retire picked absent permit placement
      (by simp [ws]) geom keeps reread wanted rfl (by simp)
  finish (pool.size == (Image.pool v).size) ws fresh geom (by
    constructor
    · refine ⟨execute none placed,⟨readings rs,observedAt hv hr,(observedAt geom reread).trans (congrArg Except.ok wanted)⟩,
        os,?_,?_⟩
      · simp [hv,oldObj,bind,Except.bind]
      · simp [geom,obj,bind,Except.bind]
    · intro same page
      change (pool.size == (Image.pool v).size) = true at same
      exact execute page (by simpa only [place,same,ite_true] using placed))

end BeforeWheel

open Editor Editor.Header Editor.Dynamic FileReading Wheel
open private equalSize from WheelDirectory
open private readPath withPath withNamedInput require queryName Image Image.names Image.dynamic Image.strtab image from Editor.Dynamic
namespace Fit.BeforeNamed
open Fit.Named
def project (src : ByteArray) (ws : Writes) : Option (PathInput src ws) := do
  let head : Area := ⟨0,64⟩
  let ⟨bounded,room,fixed⟩ ← verified ((∀ w ∈ ws, w.1+w.2.size ≤ src.size) ∧ 64 ≤ src.size ∧ preserves src [head] ws = true)
  let out := emit src ws
  have size := equalSize src ws bounded
  have hdr : out.extract 0 64 = head.bytes src := OldStorage.emit_keeps src ws [head] head fixed (by simp) room
  let ⟨(),ok⟩ ← acquire (Header.check (head.bytes src))
  let ⟨sh,hs⟩ ← BeforeWheel.projectedTable src ws (head.bytes src) false size
  let ⟨names,hn⟩ ← acquire (Section.stringTable (head.bytes src) sh.2)
  let ⟨bn⟩ ← verified (names.file.stop ≤ src.size)
  let scope := (sh.2,BeforeFit.projected src ws names.file)
  have tableAt : table out (head.bytes src) false = .ok sh := hs
  have scopeAt : namedScope out = .ok scope := by
    simp only [namedScope,Section.scope,Section.inSections,Section.rows,hdr,ok,tableAt,hn,bind,Except.bind,pure,Except.pure]
    rw [show names.file.bytes out = _ from BeforeFit.window src ws names.file bn]
  let ⟨dyn,hd⟩ ← acquire (namedIn scope ".dynamic")
  let ⟨str,ht⟩ ← acquire (namedIn scope ".dynstr")
  let pool := BeforeFit.projected src ws str.file
  let fmt := format (head.bytes src)
  have formatAt : format out = fmt := by
    have byte (j : Nat) (small : j < 64) : (out.extract 0 64)[j]? = out[j]? := by
      by_cases h : j < out.size
      · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
      · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
    simp only [fmt,← hdr,format,byte 4 (by decide),byte 5 (by decide)]
  let ⟨data,db,sb,endByte,aligned⟩ ← verified (dyn.kind ≠ 8 ∧ dyn.file.stop ≤ src.size ∧ str.file.stop ≤ src.size ∧
    pool[pool.size-1]? = some 0 ∧ dyn.file.pos % fmt.width = 0)
  let ⟨rs,hrows⟩ ← acquire (queryWords fmt (BeforeFit.projected src ws dyn.file))
  have dp : dyn.file.bytes out = BeforeFit.projected src ws dyn.file := BeforeFit.window src ws dyn.file db
  have sp : str.file.bytes out = pool := BeforeFit.window src ws str.file sb
  have db' : dyn.file.stop ≤ out.size := size ▸ db
  have sb' : str.file.stop ≤ out.size := size ▸ sb
  return ⟨dyn,str,pool,rs,sp,formatAt,fun noBits use => by
    change withNamedInput out noBits (fun d s p => do use d s p (← queryWords (format out) (d.file.bytes out))) = _
    simp [withNamedInput,scopeAt,hd,data,ht,sp,endByte,db',sb',formatAt,aligned,dp,hrows,
      require,bind,Except.bind,pure,Except.pure]⟩
end Fit.BeforeNamed
