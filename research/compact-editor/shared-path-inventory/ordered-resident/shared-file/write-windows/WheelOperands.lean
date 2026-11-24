import WheelDirectory
open Editor Header Dynamic Acquisition FileReading
open private Image Image.mk Image.active Image.ps Image.ss Image.dynamic Image.load Image.metadata
  Image.pool Image.pointer Image.length Image.strtab Image.operandTable Image.operandAbi
  Image.symbolOperands Image.versionOperandsAt versionOperands Image.operandQuery Image.dynamicOperands
  Image.operands Image.dynamicObjects Operand Operand.mk from Editor.Dynamic

namespace Wheel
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
    let ⟨values,projected⟩ ← acquire (VersionFields.filled src ws f ss)
    have found := (VersionFields.fromSites src ws f sec.file.pos sec.file.len k defn ss orig room stable fits).trans projected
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

end Wheel
