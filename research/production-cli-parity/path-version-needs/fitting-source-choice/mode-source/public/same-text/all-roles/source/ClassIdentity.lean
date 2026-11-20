import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf ClassView StoredNeeded
namespace ForcedClass

private theorem sourceBind {m : Except String α} (h : m = .ok x) (k : α → Except String β) :
    (m >>= k) = k x := by rw [h]; rfl

def certify (src text : ByteArray) : Except String (PLift
    (∀ page keep, setClassPath src text true none page keep = .ok src)) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨refs,refsRead⟩ ← marked (v.dynamicStrings src)
  if present : refs.any (fun (t,_) => t == 15 || t == 29) then
    let ⟨dyn,hd⟩ ← marked (v.section src ".dynamic")
    let ⟨pool,hp⟩ ← marked (v.section src ".dynstr")
    let ⟨_,ds⟩ ← marked (uniqueIndex v.sections (· == pool) "string pool")
    let ⟨_,dy⟩ ← marked (uniqueIndex v.sections (· == dyn) "DYNAMIC")
    let ⟨active,ha⟩ ← marked (v.format.rows src dyn.file)
    let ⟨i,hi⟩ ← marked (replacementRow active ⟨pool.file.bytes src⟩ none text)
    let row := v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size)
    if same : (StringTable.mk (pool.file.bytes src)).lookup (row .value) = some text ∧
        row .tag = 15 ∧ src[4]? = some 2 then
      have roles : (checkSetStringRoles src src text 15 []).isOk = true := by
        simp [checkSetStringRoles,checkPathStringRoles,same.2.2]; rfl
      have replaced (page) : replaceSlot src text true page = .ok src := by
        obtain ⟨name,tag,_⟩ := same
        dsimp [row] at name tag
        have self : (text == text) = true := by cases text with | mk a => exact beq_self_eq_true a
        unfold replaceSlot
        rw [sourceBind hv,sourceBind hd,sourceBind hp,sourceBind ds,sourceBind dy,sourceBind ha,sourceBind hi]
        dsimp only
        rw [name,tag]
        change (if (text == text && (15 : Nat) == 15) = true then _ else _) = _
        rw [if_pos (by simp [self])]
        change (if (checkSetStringRoles src src text 15 []).isOk = true then _ else _) = _
        rw [if_pos roles]
        rfl
      return ⟨fun page keep => by
        simp [setClassPath,hv,refsRead,present,replaced,bind,Except.bind,pure,Except.pure]⟩
    throw "source path spelling, tag or ELF class differs"
  throw "missing class path"

#print axioms certify
end ForcedClass
