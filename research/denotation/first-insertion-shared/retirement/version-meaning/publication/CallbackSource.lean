import CallbackPlan
import Storage
import JointWords
import RootPath
open Editor Header Dynamic FileReading JointFile
open private Image imageAt image Image.operandQuery Image.references Image.operands Image.pool
  Reference Reference.mk Operand.index readings readPath from Editor.Dynamic
open private VersionObservation.region from ExportView
open private unique from Editor.Dynamic
namespace CallbackSource
local instance : LawfulBEq Role where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all [BEq.beq,instBEqRole.beq]
  rfl := by intro a; cases a <;> simp [BEq.beq,instBEqRole.beq]
/-- Read dynamic, symbol and version names through original byte windows and the proposed writes. -/
private def namesAt (v : View) : Except String Observations := do
  let g ← imageAt v
  let ops ← (Image.operandQuery g v.size).run.run v
  return readings (← ops.mapM fun op => do
    let n ← StringPool.lookup (Image.pool g) (Operand.index op)
    pure (Reference.mk op n))

private theorem names_source (b : ByteArray) : namesAt (.source b) = observe b := by
  simp [namesAt,observe,Image.references,Image.operands,View.source_size]

private def namedPath (b : ByteArray) (ws : Writes) (requested : ByteArray) :
    Option (PLift (printPath? (emit b ws) = .ok (some requested))) := do
  let q ← Fit.Named.project b ws
  let ⟨h⟩ ← verified ((readPath q.pool q.words).toOption = some requested)
  return ⟨q.read requested (okOfSome h) (fun _ _ p => pure p)⟩


def arrayAt (v : View) : Except String Entry := do
  let (_,ss) ← Section.rows v false
  let scope ← Section.inSections v ss
  scope.lookup ".fini_array".toUTF8

/-- Follow PT_DYNAMIC through readable 4 KiB mappings, including the complete elected finalizer array. -/
def loaderArray (v : View) : Except String (List Nat × Nat × Nat × Nat) := do
  let f := format (v.read 0 64)
  let (_,ps) ← Section.rows v true
  unless f.wide && !f.big && compatible ps 4096 do throw "unsupported loader mapping"
  let d ← unique (ps.toList.filter (·.kind == 2)) "ambiguous PT_DYNAMIC"
  let table ← VersionObservation.region ps d.va d.file.len
  let rows ← wordsIn f (v.area table)
  let values := fun (tag : Nat) => rows.filterMap fun (k,x) => if k == tag then some x else none
  let va ← unique (values 26) "ambiguous DT_FINI_ARRAY"
  let size ← unique (values 28) "ambiguous DT_FINI_ARRAYSZ"
  let region ← VersionObservation.region ps va size
  unless (v.area region).size == size do throw "incomplete finalizer array"
  return (values 13,region.pos,va,size)

def Slots (src out : ByteArray) (r : Resource) :=
  let p := r.next-r.page+r.arr
  word (out.extract (p-8) p) 0 8 = .ok r.legacy ∧
  out.extract p (p+r.len) = src.extract r.arr (r.arr+r.len) ∧
  ∀ i, r.va-8+8*(i+1) = r.va+8*i

private def slotSource (src : ByteArray) (r : Resource) :
    Option (PLift (Slots src (emit (r.base src) r.writes) r)) := do
  let p := r.next-r.page+r.arr
  let w := (⟨true,false⟩ : Format).putWord (p-8) 0 r.legacy
  let i := r.writes.idxOf w
  let before := r.writes.take i
  let after := r.writes.drop (i+1)
  let ⟨bounds⟩ ← verified (src.size ≤ r.next ∧ r.stop ≤ src.size ∧ r.page+8 ≤ r.arr ∧
    r.arr+r.len ≤ r.stop ∧ 8 ≤ r.va ∧ r.legacy < 256^8)
  let ⟨schedule⟩ ← verified (r.writes = before ++ w :: after)
  let apart := fun (lo : Nat) (x : Nat × ByteArray) => x.1+x.2.size ≤ lo || p+r.len ≤ x.1
  let ⟨early⟩ ← verified (before.all (apart p) = true)
  let ⟨late⟩ ← verified (after.all (apart (p-8)) = true)
  return ⟨by
    simp only [List.all_eq_true,apart,Bool.or_eq_true,decide_eq_true_eq] at early late
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := bounds
    have store :=  FinalizerStorage.storage src r.page r.stop r.next r.arr r.len r.va r.legacy before after
      h0 h1 h2 h3 h4 h5 early late
    unfold Slots
    rw [schedule]
    exact store⟩

/-- Elect the finalizer and the array from the original file and the new section table independently. -/
def ElectedSlots (src out : ByteArray) (r : Resource) : Prop :=
  ∃ a b xs, arrayAt (.source src) = .ok a ∧ arrayAt (.source out) = .ok b ∧ prefixWords src = .ok xs ∧
    xs.filter (·.1 == 13) = [(13,r.legacy)] ∧
    (a.file.pos,a.file.len,a.va) = (r.arr,r.len,r.va) ∧
    (b.file.pos,b.file.len,b.va) = (r.next-r.page+r.arr-8,r.len+8,r.va-8) ∧
    a.va % max 1 a.alignment = 0 ∧ b.va % max 1 b.alignment = 0

structure Offer (src path : ByteArray) (symbol : ByteArray := "exported_api".toUTF8) where
  layout : Resource
  out : ByteArray
  bytes : out = emit (layout.base src) layout.writes
  inner : FirstRunpath.realize src path = .ok out
  pathRead : printPath? out = .ok (some path)
  slots : Slots src out layout
  elected : ElectedSlots src out layout
  loaderBefore : loaderArray (.source src) = .ok ([layout.legacy],layout.arr,layout.va,layout.len)
  loaderAfter : loaderArray (.source out) = .ok ([],layout.next-layout.page+layout.arr-8,layout.va-8,layout.len+8)
  names : ∃ old new, observe src = .ok old ∧ observe out = .ok new ∧
    new.filter (·.1 != .dynamic 29) = old ∧ new.filter (·.1 == .dynamic 29) = [(.dynamic 29,path)]
  compiledRoot : BoundedRoot.Changed src out path
  exportRead : ∃ value, VersionObservation.observe src symbol = .ok value ∧ VersionObservation.observe out symbol = .ok value
  debugger : ∃ va, debuggerSlot (.source src) = some va ∧ debuggerSlot (.source out) = some va

def fromOriginal (src path : ByteArray) (symbol : ByteArray := "exported_api".toUTF8) :
    Option (Offer src path symbol) := do
  let ⟨r,hr⟩ ← Wheel.acquire (acquire src path)
  let ⟨storage⟩ ← slotSource src r
  let base := r.base src
  let view := View.schedule base r.writes
  let out := emit base r.writes
  let ⟨original,ho⟩ ← Wheel.acquire (observe src)
  let ⟨fresh,hf⟩ ← Wheel.acquire (namesAt view)
  have newNames : observe out = .ok fresh := by simpa only [view,View.schedule_eq,names_source] using hf
  let ⟨printed⟩ ← namedPath base r.writes path
  let ⟨ret⟩ ← verified (fresh.filter (·.1 != .dynamic 29) = original ∧
    fresh.filter (·.1 == .dynamic 29) = [(.dynamic 29,path)])
  let ⟨before⟩ ← verified ((loaderArray (.source src)).toOption = some ([r.legacy],r.arr,r.va,r.len))
  let ⟨after⟩ ← verified ((loaderArray view).toOption = some ([],r.next-r.page+r.arr-8,r.va-8,r.len+8))
  let ⟨a,ha⟩ ← Wheel.acquire (arrayAt (.source src))
  let ⟨b,hb⟩ ← Wheel.acquire (arrayAt view)
  let ⟨words,hw⟩ ← Wheel.acquire (prefixWords src)
  let ⟨members⟩ ← verified (words.filter (·.1 == 13) = [(13,r.legacy)] ∧
    (a.file.pos,a.file.len,a.va) = (r.arr,r.len,r.va) ∧
    (b.file.pos,b.file.len,b.va) = (r.next-r.page+r.arr-8,r.len+8,r.va-8) ∧
    a.va % max 1 a.alignment = 0 ∧ b.va % max 1 b.alignment = 0)
  let ⟨root⟩ ← BoundedRoot.changed src base r.writes path
  let ⟨vread⟩ ← VersionObservation.preserved src base r.writes symbol
  let ⟨va,hd⟩ ← (debuggerSlot (.source src)).attach
  let ⟨debug⟩ ← verified (debuggerSlot view = some va)
  have inner : FirstRunpath.realize src path = .ok out := by
    rw [factor,hr]
    dsimp only [base,out] at newNames printed ⊢
    simp only [bind,Except.bind,Resource.finish,ho,newNames,printed,ret.1,ret.2,beq_self_eq_true,Bool.and_self,ite_true,pure,Except.pure]
  return ⟨r,out,rfl,inner,printed,storage,⟨a,b,words,ha,by simpa only [view,View.schedule_eq] using hb,hw,members⟩,
    okOfSome before,by simpa only [view,View.schedule_eq] using okOfSome after,⟨_,_,ho,newNames,ret⟩,root,vread,⟨va,hd,by simpa only [view,View.schedule_eq] using debug⟩⟩
end CallbackSource
