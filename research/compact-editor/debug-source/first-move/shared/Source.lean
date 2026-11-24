import Window
import Editor.Dynamic
open Editor Header Dynamic
open private Image image Image.dynamic Image.ps Image.ss Image.placementReads beforeLoad programFor backing sourcePages from Editor.Dynamic
namespace LoadWindow
deriving instance DecidableEq for Area
deriving instance DecidableEq for Entry

/-- Select the default storage and new directory from the original ELF. All asserted
    mapping equalities concern the full new ordered directory, including the moved PT_DYNAMIC. -/
def source (src : ByteArray) (row : WordRow) :
    Except String ((old new : Array Entry) × PLift (∀ q ∈ pageSizes,
      compatible old q = true → ∀ accept pos va len,
      filePagesWith new q accept pos va len = filePagesWith old q accept pos va len)) := do
  let v ← image src
  let ps := Image.ps v
  let d := Image.dynamic v
  let some owner ← programFor ps d | throw "no PT_DYNAMIC"
  let load ← backing ps d
  let (_,seen) ← Image.placementReads v src
  let spans := seen ++ ((Image.ss v).toList.filter (·.kind != 8)).map (·.file)
  let f := format src
  let payload := prefixBytes f [row] (d.file.bytes src)
  let some (pos,va,_) := beforeLoad v src payload spans (sourcePages ps none) | throw "no original page"
  let k := ps.findIdx (·.base == load.base)
  let i := ps.findIdx (·.base == owner.base)
  let a := ps.extract 0 k
  let b := ps.extract (k+1) i
  let c := ps.extract (i+1) ps.size
  let n := load.file.pos-pos
  let moved := {owner with va,file := ⟨pos,payload.size⟩,extent := payload.size}
  if ready : ps = ((a.push load ++ b).push owner ++ c) ∧ owner.kind ≠ 1 ∧ n ≤ load.va ∧
    0 < load.file.len ∧ load.file.len ≤ load.extent ∧
    pageSizes.all (fun q => !compatible ps q || ((load.va-n)/q == load.va/q && (load.file.pos-n)/q == load.file.pos/q)) then
    let ⟨order,kind,within,positive,backed,pages⟩ := ready
    return ⟨ps,((a.push (extended load n) ++ b).push moved ++ c),⟨by
      intro q hq eligible accept atFile addr size
      have h := List.all_eq_true.mp pages q hq
      simp [eligible] at h
      rw [order]
      exact directory a b c load owner moved n q kind kind within positive backed h.1 h.2 accept atFile addr size⟩⟩
  throw "other original program order or LOAD extent"
end LoadWindow
