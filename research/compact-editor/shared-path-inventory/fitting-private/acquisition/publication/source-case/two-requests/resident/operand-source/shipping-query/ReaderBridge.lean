import Projection
import Batteries.Tactic.OpenPrivate
import Loops
open Editor Editor.Header Acquisition
open private Image Image.mk Image.ps Image.ss Image.metadata Image.dynamic Image.pool Image.strtab Image.load Image.pointer Image.length Image.active
  Image.value Image.has Image.itaniumPLT Image.classicPLT Image.alphaPLT Image.mipsO32 Image.ppc32ABI Image.classicPPC Image.hashQuery Image.relocationQuery
  Image.operandQuery Image.operands Row Row.tag Row.value Row.operand Operand Operand.mk stringTag unique backing require from Editor.Dynamic
namespace Editor.Dynamic
def Image.operandAbi (v : Image) (head : ByteArray) (f : Header.Format) : Reading Unit := do
  let machine ← f.read head 18 2
  let emptyPpc64 := f.wide && machine == 21 && (f.read head 48 4).toOption == some 2 && (Image.active v).all fun r =>
    ![2,3,7,8,9,17,18,19,20,23,35,36,37,0x6ffffff9,0x6ffffffa].contains (Row.tag r) &&
    ((Row.tag r) < 0x70000000 || (Row.tag r) > 0x7fffffff || ((Row.tag r) == 0x70000003 && (Row.value r) == 0))
  require (emptyPpc64 || (machine == 50 && (Image.itaniumPLT v) head) || ([18,42].contains machine && (Image.classicPLT v) head (machine == 18)) || (machine == 0x9026 && (Image.alphaPLT v) head) || (machine == 8 && (Image.mipsO32 v) head && (Image.has v) 3) || (machine == 20 && ((Image.ppc32ABI v) head || (Image.classicPPC v) head)) || (if f.wide then [62,183] else [3,22,40,183]).contains machine) "unsupported ELF relocation ABI"
  require (![0x6000000f,0x60000010,0x60000011,0x60000012].any (Image.has v)) "packed relocation profile"

def Image.dynamicOperands (v : Image) (f : Header.Format) : List Operand :=
  let dynamicName := fun t => stringTag t || [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].contains t
  let lastSoname := ((Image.active v).findRev? (fun r => Row.tag r == 14)).map Row.operand
  ((Image.active v).filter (fun r => dynamicName (Row.tag r))).map fun r =>
    let role := if (Row.tag r) == 14 && some (Row.operand r) != lastSoname then .earlierSoname else Role.dynamic (Row.tag r)
    Operand.mk role (Row.operand r) f.width (Row.value r)

def Image.symbolOperands (v : Image) (head : ByteArray) (f : Header.Format) : Reading (List Operand) := do
  let stride := f.pick 16 24
  let mut refs := []
  require ((← f.read head (f.pick 50 62) 2) != (Image.dynamic v).info) "shared section-name/dynamic string table"
  for sec in (Image.ss v) do
    if sec.info != (Image.dynamic v).info || sec.base == (Image.dynamic v).base then continue
    if sec.kind == 11 || sec.kind == 2 then
      require ((Image.ss v).all (fun s => s.base == sec.base || s.kind == 8 || !s.file.overlaps sec.file)) "overlapping symbol owner"
      require ((← field f (sec.base+f.pick 36 56) f.width) == stride && sec.file.len % stride == 0) "invalid symbol stride"
      for i in [:sec.file.len/stride] do
        let off := sec.file.pos + stride*i
        let index ← field f off 4
        refs := Operand.mk (if index == 0 then .unnamedSymbol else .symbol) off 4 index :: refs
    else if sec.kind != 0x6ffffffd && sec.kind != 0x6ffffffe then
      throw "uninterpreted section linked to the dynamic string table"
  return refs.reverse

def Image.operandTable (v : Image) (head : ByteArray) (f : Header.Format)
    (kind ptr num : Nat) : Reading (Option (Entry × Nat)) := do
  let stride := f.pick 16 24
  let candidates := (Image.ss v).toList.filter (·.kind == kind)
  if candidates.isEmpty && !((Image.has v) ptr || (Image.has v) num) then
    if kind == 11 then require (![4,0x6ffffef5,7,8,17,18,23,2,20].any (Image.has v)) "runtime symbols lack a table"
    return none
  let sec ← unique candidates "ambiguous dynamic symbol or version owner"
  let _ ← backing (Image.ps v) sec
  require (sec.info == (Image.dynamic v).info && sec.va == (← (Image.value v) ptr) &&
    (Image.ss v).all (fun s => s.base == sec.base || s.kind == 8 || !s.file.overlaps sec.file))
    "version or dynamic symbol owners differ"
  let count ← (Image.value v) num
  if kind == 11 then
    require (count == stride) "invalid DT_SYMENT"
    let symbols := sec.file.len/stride
    let _ ← (Image.hashQuery v) f sec symbols (fun _ _ _ => true)
    let _ ← (Image.relocationQuery v) head symbols false []
    return none
  else
    require ((← field f (sec.base+f.pick 28 44) 4) == count) "version record counts differ"
    return some (sec,count)

def versionOperands (definition : Bool) (words : List (Bool × Nat × Nat)) : List Operand :=
  words.map fun (provider,off,index) =>
    Operand.mk (if provider then .versionFile else if definition then .versionDef else .versionNeed) off 4 index

def Image.versionOperandsAt (v : Image) (head : ByteArray) (size kind ptr num : Nat) : Reading (List Operand) := do
  let f := Header.format head
  let some (sec,count) ← v.operandTable head f kind ptr num | return []
  let definition := kind == 0x6ffffffd
  return versionOperands definition (← Versions.wordQuery f size sec.file.pos sec.file.len count definition)

def Image.factored (v : Image) (size : Nat) : Reading (List Operand) := do
  let v := (Image.mk (Image.ss v) (Image.ps v) (Image.metadata v) (Image.strtab v) (Image.load v) (Image.dynamic v) (Image.pointer v) (Image.length v) (Image.active v) .empty)
  let head ← fetch ⟨0,64⟩
  let f := Header.format head
  v.operandAbi head f
  let syms ← v.symbolOperands head f
  let _ ← v.operandTable head f 11 6 11
  let needs ← v.versionOperandsAt head size 0x6ffffffe 0x6ffffffe 0x6fffffff
  let defs ← v.versionOperandsAt head size 0x6ffffffd 0x6ffffffc 0x6ffffffd
  return v.dynamicOperands f ++ syms ++ needs ++ defs

private def Image.symAcc (v : Image) (_head : ByteArray) (f : Header.Format) (acc : List Operand) : Reading (List Operand) := do
  let stride := f.pick 16 24
  let mut refs := acc
  for sec in (Image.ss v) do
    if sec.info != (Image.dynamic v).info || sec.base == (Image.dynamic v).base then continue
    if sec.kind == 11 || sec.kind == 2 then
      require ((Image.ss v).all (fun s => s.base == sec.base || s.kind == 8 || !s.file.overlaps sec.file)) "overlapping symbol owner"
      require ((← field f (sec.base+f.pick 36 56) f.width) == stride && sec.file.len % stride == 0) "invalid symbol stride"
      for i in [:sec.file.len/stride] do
        let off := sec.file.pos + stride*i
        let index ← field f off 4
        refs := Operand.mk (if index == 0 then .unnamedSymbol else .symbol) off 4 index :: refs
    else if sec.kind != 0x6ffffffd && sec.kind != 0x6ffffffe then
      throw "uninterpreted section linked to the dynamic string table"
  return refs
private def Image.tableAcc (v : Image) (head : ByteArray) (size : Nat) (ts : List (Nat × Nat × Nat)) (acc : List Operand) : Reading (List Operand) := do
  let f := Header.format head
  let stride := f.pick 16 24
  let mut refs := acc
  for (kind,ptr,num) in ts do
    let candidates := (Image.ss v).toList.filter (·.kind == kind)
    if candidates.isEmpty && !((Image.has v) ptr || (Image.has v) num) then
      if kind == 11 then require (![4,0x6ffffef5,7,8,17,18,23,2,20].any (Image.has v)) "runtime symbols lack a table"
      continue
    let sec ← unique candidates "ambiguous dynamic symbol or version owner"
    let _ ← backing (Image.ps v) sec
    require (sec.info == (Image.dynamic v).info && sec.va == (← (Image.value v) ptr) &&
      (Image.ss v).all (fun s => s.base == sec.base || s.kind == 8 || !s.file.overlaps sec.file))
      "version or dynamic symbol owners differ"
    let count ← (Image.value v) num
    if kind == 11 then
      require (count == stride) "invalid DT_SYMENT"
      let symbols := sec.file.len/stride
      let _ ← (Image.hashQuery v) f sec symbols (fun _ _ _ => true)
      let _ ← (Image.relocationQuery v) head symbols false []
    else
      require ((← field f (sec.base+f.pick 28 44) 4) == count) "version record counts differ"
      let definition := kind == 0x6ffffffd
      for (provider,off,index) in ← Versions.wordQuery f size sec.file.pos sec.file.len count definition do
        let role := if provider then .versionFile else if definition then .versionDef else .versionNeed
        refs := Operand.mk role off 4 index :: refs
  return refs
private theorem Image.symAcc_append (v : Image) (head : ByteArray) (f : Header.Format) (acc suffix : List Operand) :
    v.symAcc head f (acc++suffix) = (·++suffix) <$> v.symAcc head f acc := by
  simp only [Image.symAcc,bind_pure,bind_pure_comp]
  generalize (Image.ss v) = arr
  cases arr with
  | mk ss =>
    simp only [List.forIn_toArray]
    apply loopState (k := (· ++ suffix))
    intro sec xs
    split
    · simp [*,StepState]
    · rename_i h1
      try simp only [h1,↓reduceIte]
      split
      · rename_i h2
        simp only [map_bind,Functor.map_map]
        repeat' (first | rw [rangeWords]; simp [Functor.map_map,StepState]; done | congr 1; funext x)

      · rename_i h2
        try simp only [h2,↓reduceIte]
        split <;> simp [*,StepState]

private def Image.legacyParts (v : Image) (size : Nat) : Reading (List Operand) := do
  let v := (Image.mk (Image.ss v) (Image.ps v) (Image.metadata v) (Image.strtab v) (Image.load v) (Image.dynamic v) (Image.pointer v) (Image.length v) (Image.active v) .empty)
  let head ← fetch ⟨0,64⟩
  let f := Header.format head
  v.operandAbi head f
  require ((← f.read head (f.pick 50 62) 2) != (Image.dynamic v).info) "shared section-name/dynamic string table"
  let xs ← v.symAcc head f (v.dynamicOperands f).reverse
  return (← v.tableAcc head size [(11,6,11),(0x6ffffffe,0x6ffffffe,0x6fffffff),(0x6ffffffd,0x6ffffffc,0x6ffffffd)] xs).reverse

private theorem Image.legacy_eq (v : Image) (size : Nat) : (Image.operandQuery v) size = v.legacyParts size := by
  simp only [Image.operandQuery,Image.legacyParts,Image.operandAbi,Image.symAcc,Image.tableAcc,
    Image.dynamicOperands,List.map_reverse,bind_assoc,bind_pure]

private theorem Image.table_cons (v : Image) (head : ByteArray) (size kind ptr num : Nat)
    (ts : List (Nat × Nat × Nat)) (acc : List Operand) :
    v.tableAcc head size ((kind,ptr,num)::ts) acc = (v.versionOperandsAt head size kind ptr num >>= fun words => v.tableAcc head size ts (words.reverse ++ acc)) := by
  let skip := ((Image.ss v).toList.filter (·.kind == kind)).isEmpty && !((Image.has v) ptr || (Image.has v) num)
  by_cases h : skip = true <;> by_cases sy : kind == 11
  all_goals simp only [skip] at h
  all_goals simp only [Image.tableAcc,Image.versionOperandsAt,Image.operandTable,List.forIn_cons,h,sy,
    Bool.false_eq_true,↓reduceIte,pure_bind,bind_assoc,bind_pure,List.reverse_nil,List.nil_append,versionOperands,pushRows]
  all_goals try rfl

private theorem Image.symbols_parts (v : Image) (head : ByteArray) (f : Header.Format) :
    v.symbolOperands head f = (do
      require ((← f.read head (f.pick 50 62) 2) != (Image.dynamic v).info) "shared section-name/dynamic string table"
      return (← v.symAcc head f []).reverse) := by
  simp only [Image.symbolOperands,Image.symAcc,bind_pure]

private theorem Image.withDynamic (v : Image) (head : ByteArray) (f : Header.Format) :
    v.symAcc head f (v.dynamicOperands f).reverse =
      (· ++ (v.dynamicOperands f).reverse) <$> v.symAcc head f [] := by
  simpa only [List.nil_append] using v.symAcc_append head f [] (v.dynamicOperands f).reverse

private theorem Image.firstTable (v : Image) (head : ByteArray) (size : Nat) :
    v.versionOperandsAt head size 11 6 11 =
      (v.operandTable head (Header.format head) 11 6 11 >>= fun _ => pure []) := by
  by_cases h : ((Image.ss v).toList.filter (·.kind == 11)).isEmpty && !((Image.has v) 6 || (Image.has v) 11)
  all_goals simp only [Image.versionOperandsAt,Image.operandTable,h,show (11 == 11) = true from rfl,Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind]
  all_goals try rfl

private theorem Image.table_nil (v : Image) (head : ByteArray) (size : Nat) (acc : List Operand) :
    v.tableAcc head size [] acc = pure acc := by simp [Image.tableAcc]

/-- All original successes, refusal text and requested reads coincide on arbitrary byte responses. -/
theorem operandQuery_factored (v : Image) (size : Nat) : (Image.operandQuery v) size = v.factored size := by
  rw [Image.legacy_eq]
  simp only [Image.legacyParts,Image.factored,Image.table_cons,Image.table_nil,Image.firstTable,
    Image.withDynamic,Image.symbols_parts,
    bind_assoc,pure_bind,bind_map_left,List.reverse_nil,List.nil_append,List.reverse_append,
    List.reverse_reverse,List.append_assoc]
#print axioms operandQuery_factored

end Editor.Dynamic
