import DynamicMapped
import ProjectedSites
open Editor Header Dynamic Acquisition VersionOptic
open private Image Image.operandTable Image.versionOperandsAt versionOperands Operand Operand.mk
  Operand.role Operand.index Operand.offset Operand.width from Editor.Dynamic
open private verified held from NumericSource
namespace PackageOperands

private def cell (definition : Bool) (s : Versions.Named Unit) (i : Nat) : Operand :=
  Operand.mk (if s.1 then .versionFile else if definition then .versionDef else .versionNeed) s.2.1 4 i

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
    return ⟨ss.map (fun s => cell defn s (original s.2.1)),by
      simp only [hc] at sel; dsimp only [f] at sel
      simp only [Image.versionOperandsAt,evalBind,sel,okBind]
      change (eval _ (Versions.wordQuery f _ _ _ _ defn) >>= _) = _
      have actual := fromSites src ws f sec.file.pos sec.file.len k defn ss elected room safe fits
      have found : filled src ws f ss = .ok expected := by
        cases h : filled src ws f ss <;> simp_all [Except.toOption]
      rw [show eval _ _ = _ from actual.trans found]
      change Except.ok (versionOperands defn (ss.map _)) = Except.ok _
      congr 1
      simp only [versionOperands,List.map_map]
      apply List.map_congr_left
      intro s hs
      obtain ⟨provider,off,u⟩ := s
      cases provider <;> cases d : defn <;>
        simp [cell,update]⟩
end PackageOperands
