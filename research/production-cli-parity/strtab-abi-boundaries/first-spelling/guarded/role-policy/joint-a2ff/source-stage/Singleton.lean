import FirstActual
open Patchelf.Elf Patchelf.Elf.Adapter
namespace FirstStage
def nulPool : StringTable := ⟨⟨#[0]⟩⟩

theorem no_spelling (path : ByteArray) (nonempty : path.size ≠ 0) :
    nulPool.findOffsetOf path = none := by
  change StringTable.findOffsetOf.loop nulPool path 0 = none
  rw [StringTable.findOffsetOf.loop]
  have nul : StringTable.findNullFrom nulPool.bytes 0 0 = some ByteArray.empty := by rw [StringTable.findNullFrom]; rfl
  rw [dif_pos (by decide),nul]
  have different : ¬ByteArray.empty = path := by rintro rfl; exact nonempty rfl
  dsimp only
  rw [if_neg different,StringTable.findOffsetOf.loop,dif_neg (by decide)]

private theorem samePool (v : ValidElfFile) (mode : Bool) (a b : StringSection)
    (ha : v.dynstr.size ≤ a.size) (hb : v.dynstr.size ≤ b.size) (i : Fin a.size) (j : Fin b.size)
    (pool : a = b) (offset : i.val = j.val) :
    setPathInPool v mode a ha i = setPathInPool v mode b hb j := by
  subst b; rw [Fin.ext offset]

theorem singleton_action (src : ByteArray) (e : ElfFile) (v : ValidElfFile) (mode : Bool) (path : ByteArray)
    (rows : Array DynEntry) (original : e.dynamic = some rows)
    (absent : rows.filter (·.isRpathish) = #[]) (present : v.dynamic.isSome)
    (one : v.dynstr.toTable = nulPool) (nonempty : path.size ≠ 0) :
    ∃ (grow : v.dynstr.size ≤ (nulPool.appendPathBytes path).size)
      (width : 1 < (nulPool.appendPathBytes path).size),
      replacePathBytes src e v mode path present none =
        setPathInPool v mode (nulPool.appendPathBytes path) grow ⟨1,width⟩ := by
  have originalSize : v.dynstr.size = 1 := congrArg (·.bytes.size) one
  have length : (nulPool.appendPathBytes path).size = 1+path.size+1 := by
    simp [nulPool,StringTable.appendPathBytes,ByteArray.size_push]; rfl
  have excl : exclusivePath? src e v none = none := by
    unfold exclusivePath?
    rw [original]
    change (match rows.filter _ with | #[p] => _ | _ => none) = none
    rw [absent]
    rfl
  have stored : v.dynstr.findOffsetOf path = none := by
    unfold StringSection.findOffsetOf
    rw [one,no_spelling path nonempty]
  refine ⟨by omega,by omega,?_⟩
  unfold replacePathBytes
  simp only [dif_neg (by omega : ¬v.dynstr.size = 0),excl,stored]
  apply samePool
  · exact congrArg (·.appendPathBytes path) one
  · exact originalSize
end FirstStage
#print axioms FirstStage.singleton_action
