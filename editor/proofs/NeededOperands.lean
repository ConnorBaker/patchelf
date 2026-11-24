import VersionFields
import ResidentNames

/-! Transport the ordered DYNAMIC, symbol and GNU version operands at their source-elected locations. -/

open Editor Header Dynamic Acquisition FileReading VersionFields
open private Image Image.mk Image.active Image.pool Image.ss Image.ps Image.dynamic Image.load
  Image.metadata Image.length Image.strtab Image.pointer Row Row.mk Row.tag Row.value Row.operand
  Image.dynamicOperands Operand Operand.role Operand.mk Operand.offset Operand.width Operand.index
  stringTag Image.operandTable Image.versionOperandsAt versionOperands Image.operandAbi
  Image.symbolOperands Image.operandQuery Image.operands Reference Reference.toOperand from Editor.Dynamic

namespace PackageOperands

private def emptyPool (v : Image) :=
  Image.mk (Image.ss v) (Image.ps v) (Image.metadata v) (Image.strtab v) (Image.load v)
    (Image.dynamic v) (Image.pointer v) (Image.length v) (Image.active v) .empty

private def headArea : Area := ⟨0,64⟩

private def held (src : ByteArray) (ws : Writes) (q : Reading α) :
    Option {x : α // eval src q = .ok x ∧ eval (emit src ws) q = .ok x} := do
  let ⟨x,eq⟩ ← (witness (eval src q)).toOption
  let ⟨safe⟩ ← verified (Fit.Local.permits q.run src ws = true)
  return ⟨x,eq,(Fit.Local.same _ _ _ safe).trans eq⟩

def newNeeded (n : Nat) (r : Row) := if Row.tag r == 1 then Row.mk (Row.tag r) n (Row.operand r) else r

def update (n : Nat) (op : Operand) : Operand :=
  if Operand.role op = .dynamic 1 ∨ Operand.role op = .versionFile then
    Operand.mk (Operand.role op) (Operand.offset op) (Operand.width op) n else op

private theorem tag (n : Nat) (r : Row) : Row.tag (newNeeded n r) = Row.tag r := by unfold newNeeded; split <;> rfl
private theorem atPos (n : Nat) (r : Row) : Row.operand (newNeeded n r) = Row.operand r := by unfold newNeeded; split <;> rfl

private theorem last (rs : List Row) (n : Nat) :
    ((rs.map (newNeeded n)).findRev? (fun r => Row.tag r == 14)).map Row.operand =
    (rs.findRev? (fun r => Row.tag r == 14)).map Row.operand := by
  simp only [List.findRev?_eq_find?_reverse,←List.map_reverse,List.find?_map,Function.comp_def,tag,
    Option.map_map,atPos]

theorem dynamicRows {old fresh : Image} (f : Format) (n : Nat)
    (rows : Image.active fresh = (Image.active old).map (newNeeded n)) :
    Image.dynamicOperands fresh f = (Image.dynamicOperands old f).map (update n) := by
  simp only [Image.dynamicOperands,rows,last,List.filter_map,Function.comp_def,tag,List.map_map]
  apply List.map_congr_left
  intro r hr
  by_cases h : Row.tag r = 1
  · simp [newNeeded,update,h]
  · simp only [newNeeded,beq_iff_eq,h,ite_false]
    by_cases s : Row.tag r = 14
    · simp [update,s]; split <;> simp
    · simp [update,s,h]

/-- Only the original version sites' four-byte numeric readings can differ.
    The source check tests each projected index, including every retained auxiliary name. -/
def mappedVersion (src : ByteArray) (ws : Writes) (v : Image) (head : ByteArray) (n kind ptr count : Nat) :
    Option {old : List Operand // eval (emit src ws) (Image.versionOperandsAt v head (emit src ws).size kind ptr count) =
      .ok (old.map (update n))} := do
  let f := format head
  let ⟨choice,_,sel⟩ ← held src ws (Image.operandTable v head f kind ptr count)
  match hc : choice with
  | none => return ⟨[],by
      simp only [hc] at sel; dsimp only [f] at sel
      simp only [Image.versionOperandsAt,evalBind,sel,okBind,evalPure,List.map_nil]⟩
  | some (sec,k) =>
    let defn := kind == 0x6ffffffd
    let q := Versions.sites f src.size sec.file.pos sec.file.len k defn
    let ⟨ss,elected⟩ ← (witness (q.run.run src)).toOption
    let ⟨room⟩ ← verified (sec.file.pos+sec.file.len ≤ src.size)
    let ⟨fits⟩ ← verified (∀ s ∈ ss, s.2.1+4 ≤ src.size)
    let ⟨safe⟩ ← verified (Fit.Local.permits q.run src ws = true)
    let original := fun off => (f.read ((⟨off,4⟩ : Area).bytes src) 0 4).toOption.getD 0
    let expected := ss.map fun s => (s.1,s.2.1,if s.1 then n else original s.2.1)
    let ⟨values⟩ ← verified ((filled src ws f ss).toOption = some expected)
    return ⟨versionOperands defn (ss.map fun s => (s.1,s.2.1,original s.2.1)),by
      simp only [hc] at sel; dsimp only [f] at sel
      simp only [Image.versionOperandsAt,evalBind,sel,okBind]
      change (eval _ (Versions.wordQuery f _ _ _ _ defn) >>= _) = _
      have actual := fromSites src ws f sec.file.pos sec.file.len k defn ss elected room safe fits
      have found : filled src ws f ss = .ok expected := okOfSome values
      rw [show eval _ _ = _ from actual.trans found]
      change Except.ok (versionOperands defn (ss.map _)) = Except.ok _
      congr 1
      simp only [versionOperands,List.map_map]
      apply List.map_congr_left
      intro s hs
      obtain ⟨provider,off,u⟩ := s
      cases provider <;> cases d : defn <;>
        simp [update]⟩

deriving instance DecidableEq for Operand

theorem symbolsQuery {old fresh : Image} (head : ByteArray) (f : Format)
    (sections : Image.ss fresh = Image.ss old) (owner : Image.dynamic fresh = Image.dynamic old) :
    Image.symbolOperands fresh head f = Image.symbolOperands old head f := by
  simp only [Image.symbolOperands,sections,owner]

/-- A single original DYNAMIC NEEDED and each original provider cell elect the resident spelling.
    Only the source inventory is checked for order. The output inventory follows by mapping. -/
def mapped (src : ByteArray) (ws : Writes) (old fresh : Image) (n : Nat) (rs : List Reference) (req : Request)
    (rows : Image.active fresh = (Image.active old).map (newNeeded n))
    (sections : Image.ss fresh = Image.ss old) (owner : Image.dynamic fresh = Image.dynamic old) :
    Option (PLift (Image.operands fresh (emit src ws) = .ok ((rs.map (Resident.rewrite (Image.pool fresh) req)).map Reference.toOperand))) := do
  let v := emptyPool fresh; let u := emptyPool old
  let ⟨head,_,headEq⟩ ← held src ws (fetch headArea)
  let f := format head
  let ⟨(),_,abi⟩ ← held src ws (Image.operandAbi v head f)
  let ⟨syms,_,symOld⟩ ← held src ws (Image.symbolOperands u head f)
  have eq := symbolsQuery (old := u) (fresh := v) head f sections owner
  have sym := (congrArg (eval (emit src ws)) eq).trans symOld
  let ⟨_,_,runtime⟩ ← held src ws (Image.operandTable v head f 11 6 11)
  let ⟨needs,vn⟩ ← mappedVersion src ws v head n 0x6ffffffe 0x6ffffffe 0x6fffffff
  let ⟨defs,vd⟩ ← mappedVersion src ws v head n 0x6ffffffd 0x6ffffffc 0x6ffffffd
  let ⟨fixed⟩ ← verified (∀ s ∈ syms, update n s = s)
  let before := Image.dynamicOperands u f ++ syms ++ needs ++ defs
  let ⟨partition⟩ ← verified (rs.map Reference.toOperand = before)
  let ⟨names⟩ ← verified (∀ r ∈ rs, update n (Reference.toOperand r) = Reference.toOperand (Resident.rewrite (Image.pool fresh) req r))
  have basis : before.map (update n) = (rs.map (Resident.rewrite (Image.pool fresh) req)).map Reference.toOperand := by
    rw [←partition,List.map_map,List.map_map]
    exact List.map_congr_left names
  have dyn := dynamicRows (old := u) (fresh := v) f n rows
  have stable : syms.map (update n) = syms := by
    simpa only [List.map_id_fun,id_eq] using (List.map_congr_left (g := id) fixed)
  return ⟨by
    rw [←basis]
    change eval _ (Image.operandQuery fresh _) = _
    unfold Image.operandQuery
    dsimp only [v,u,emptyPool,headArea,f] at headEq abi sym runtime vn vd dyn
    simp only [evalBind,headEq,okBind,abi,sym,runtime,vn,vd,evalPure,dyn,before,List.map_append,stable]
    rfl⟩

end PackageOperands
