import ElfInput
import WheelStage
open Editor Header Dynamic Acquisition
open private PackageBinding.ElfInput.saved from ElfInput

open private Image Image.ss Image.ps Image.strtab Image.dynamic Image.references Image.active Image.value Image.operandQuery Image.relocationQuery Image.relativeReferent Image.relocationReads sourcePages image Row Row.tag Row.value Row.operand Role.isPath Reference Reference.name Reference.toOperand Operand Operand.role Operand.index Operand.offset Operand.width from Editor.Dynamic

structure Evidence where
  words : List (Nat × Nat × Nat × ByteArray)
  spans : List (Nat × Nat × ByteArray)
  destinations : List (Nat × Nat)
  implicit : List (Nat × Nat)
  fileReads : List Area
  pool : ByteArray
  pages : List Nat

def evidence (src : ByteArray) : Except String Evidence := do
  let v ← image src
  let refs ← Image.references v src
  let ps := (Image.ps v)
  let layout ← [(11,6),(5,4),(0x6ffffff6,0x6ffffef5),(0x6ffffffe,0x6ffffffe),
      (0x6ffffffd,0x6ffffffc),(0x6fffffff,0x6ffffff0),(4,7)].filterMapM fun (t,k) => do
    let sections := (Image.ss v).toList.filter (·.kind == t)
    let tags := (Image.active v).filter (fun r => Row.tag r == k)
    if sections.isEmpty && tags.isEmpty then return none
    let [tag] := tags | throw "ambiguous or absent active root"
    let addr := Row.value tag
    let [sec] := sections.filter (·.va == addr) | throw "no unique corresponding declaration"
    let width ← if k == 7 then Image.value v 8 else pure sec.file.len
    let (_,pos) ← Linkage.mapped ps ⟨addr,width⟩
    unless pos == sec.file.pos && width == sec.file.len do throw "independent root has different extent"
    return some (addr,width,src.extract pos (pos+width))
  let ja ← Image.value v 23
  let js ← Image.value v 2
  let (_,jo) ← Linkage.mapped ps ⟨ja,js⟩
  let spans := (ja,js,src.extract jo (jo+js))::layout
  let pool := (Image.strtab v).file.bytes src
  let refs := refs.filter (fun r => !Role.isPath (Operand.role (Reference.toOperand r)))
  let words := refs.map fun r => ((Operand.offset (Reference.toOperand r)),(Operand.index (Reference.toOperand r)),(Image.strtab v).va+(Operand.index (Reference.toOperand r)),(Reference.name r).push 0)
  let support ← Image.relocationReads v src [4096] true []
  let d ← Linkage.mapped ps ⟨(Image.dynamic v).va,(Image.dynamic v).file.len⟩
  unless d.2 == (Image.dynamic v).file.pos do throw "runtime directory and section differ"
  let f := Header.format src
  let regs := DynamicStartup.values ((Image.active v).map fun r => ((Row.tag r),(Row.value r))) true (← f.read src 18 2)
  let cells := (Image.active v).zip regs.toList |>.filterMap fun (r,k) => match k with
    | .raw => none
    | _ => some ((Image.dynamic v).va+(Row.operand r)-(Image.dynamic v).file.pos,f.width)
  let implicit := ((← Image.value v 3)+f.width,2*f.width)::cells
  let ranges := spans.map (fun (a,n,_) => Area.mk a n) ++ words.map (fun (_,_,a,n) => Area.mk a n.size)
  for (a,n) in implicit ++ support.destinations.map (fun d => (d.pos,d.len)) do
    unless ranges.all (fun r => !(Area.mk a n).overlaps r) do throw s!"overlapping earlier write {a} / {n}"
  let fileReads ← ranges.mapM fun r => do
    let (_,pos) ← Linkage.mapped ps r
    unless Header.filePagesWith ps 4096 (fun p => p &&& 6 == 4) pos r.pos r.len && pos+r.len ≤ src.size do throw "not positive file-backed read-only"
    return Area.mk pos r.len
  let operands := refs.map (fun r => Area.mk (Operand.offset (Reference.toOperand r)) (Operand.width (Reference.toOperand r)))
  return ⟨words,spans,support.destinations.map (fun d => (d.pos,d.len)),implicit,fileReads ++ operands,pool,sourcePages ps none⟩

/-- The scheduler proves that the source-computed file is the ordinary pure SET result. -/
def framed? (src name : ByteArray) (q : Reading α) (wanted : α) (old : q.run.run src = .ok wanted) :
    Option {out : ByteArray // edit src (setSearchPath true name) none = .ok out ∧ q.run.run out = .ok wanted} :=
  Wheel.withWrites src (setSearchPath true name) fun _ ws _ _ delivered _ => do
    if h : Fit.Local.permits q.run src ws then
      return ⟨emit src ws,delivered.1.1,(Fit.Local.same q.run src ws h).trans old⟩
    none

/-- The same paid fetches need not give the same answer after the query's Image is re-elected. -/
private def compareQueries (x y : ByteArray) (name : ByteArray) (held : List Area) : IO Unit := do
  let some ws := Wheel.withWrites x (setSearchPath true name) fun _ writes _ _ _ _ => some writes
    | throw (IO.userError "missing ordinary schedule")
  unless emit x ws == y do throw (IO.userError "schedule differs from public output")
  let original ← IO.ofExcept (image x)
  let fresh ← IO.ofExcept (image y)
  let rel (v : Image) (b : ByteArray) : Except String (Reading MemorySupport) := do
    let [sym] := (Image.ss v).toList.filter (·.kind == 11) | throw "missing DYNSYM"
    return Image.relocationQuery v (b.extract 0 64) (sym.file.len/24) true [4096] (Image.relativeReferent v [4096])
  let check {α : Type} (a b : Reading α) : IO (α × α × Nat) := do
    unless a.run.spans x == b.run.spans y && Fit.Local.permits a.run x ws do throw (IO.userError "changed query inputs")
    return (← IO.ofExcept (a.run.run x), ← IO.ofExcept (b.run.run y), (a.run.spans x).length)
  let (o,n,reads) ← check (← IO.ofExcept (rel original x)) (← IO.ofExcept (rel fresh y))
  let (p,q,ops) ← check (Image.operandQuery original x.size) (Image.operandQuery fresh y.size)
  let numeric (rows : List Operand) := rows.map fun r => (Operand.role r, Operand.offset r, Operand.index r, Operand.width r)
  let [ptr] := (Image.active original).filter (fun r => Row.tag r == 0x6ffffff0) | throw (IO.userError "missing VERSYM")
  let root := Area.mk (Row.operand ptr) (Header.format x).width
  unless o.ranges == n.ranges && o.destinations == n.destinations && numeric p != numeric q &&
      held.all (!root.overlaps ·) do throw (IO.userError "expected captured-root counterexample")
  IO.println s!"equal relocation support over {reads} held reads; different operand answers over {ops}; VERSYM operand {root.pos} outside frame"

def main (args : List String) : IO Unit := do
  let [p,name,q] := args | throw (IO.userError "expected original, requested forced path, ordinary result")
  let x ← IO.FS.readBinFile p; let y ← IO.FS.readBinFile q
  let l ← IO.ofExcept (evidence x); let r ← IO.ofExcept (evidence y)
  compareQueries x y name.toUTF8 l.fileReads
  let query : Reading (List ByteArray) := l.fileReads.mapM fetch
  let ⟨observed,initial⟩ ← IO.ofExcept (Dynamic.witness (query.run.run x))
  let some output := framed? x name.toUTF8 query observed initial | throw (IO.userError "no source-qualified ordinary result")
  unless output.val == y do throw (IO.userError "ordinary argv differs from source qualification")
  let savedX ← IO.ofExcept (PackageBinding.ElfInput.withStrings x (PackageBinding.ElfInput.saved x))
  let savedY ← IO.ofExcept (PackageBinding.ElfInput.withStrings y (PackageBinding.ElfInput.saved y))
  let keys := List.range 32768
  let bound := (keys.filter (savedX · |>.isSome)).length
  unless bound > 0 && keys.all (fun k => savedX k == savedY k) && l.words == r.words &&
      l.spans == r.spans && l.destinations == r.destinations && l.implicit == r.implicit &&
      l.pool != r.pool do throw (IO.userError "expected stable inputs with changed string table")
  IO.println s!"allocated slots={bound}; all 32768 bounded roster entries agree"
  IO.println s!"refs={l.words.length}/{r.words.length}, equal operand/index/VA/terminated = {l.words == r.words}, equal index/VA/wire = {l.words.map Prod.snd == r.words.map Prod.snd}"
  IO.println s!"roster & RELA spans={l.spans.map fun s => (s.1,s.2.1)} equal={l.spans==r.spans}, explicit stores={l.destinations.length} equal={l.destinations==r.destinations}, implicit/adjusted={l.implicit.length} equal={l.implicit==r.implicit}, pool={l.pool.size}/{r.pool.size} equal={l.pool==r.pool}, pages={l.pages}"
