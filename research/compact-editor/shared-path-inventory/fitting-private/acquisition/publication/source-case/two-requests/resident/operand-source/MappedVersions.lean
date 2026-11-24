import DynamicMapped
import After
import Compat
open Editor Header Dynamic Acquisition VersionOptic
open private Image Image.operandTable Image.versionOperandsAt versionOperands Operand Operand.mk
  Operand.role Operand.index Operand.offset Operand.width from Editor.Dynamic
open private verified held from NumericSource
namespace PackageOperands

private def cell (definition : Bool) (s : VersionSurface.Named Unit) (i : Nat) : Operand :=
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
    let q := VersionSurface.sites f src.size sec.file.pos sec.file.len k defn
    let ⟨ss,elected⟩ ← (witness (q.run.run src)).toOption
    let ⟨room⟩ ← verified (sec.file.pos+sec.file.len ≤ src.size)
    let ⟨safe⟩ ← verified (Fit.Local.permits q.run src ws = true)
    let original := fun off => numeric f ((⟨off,4⟩ : Area).bytes src)
    let ⟨values⟩ ← verified (∀ s ∈ ss, indexAfter src ws f s.2.1 = if s.1 then n else original s.2.1)
    return ⟨ss.map (fun s => cell defn s (original s.2.1)),by
      simp only [hc] at sel; dsimp only [f] at sel
      simp only [Image.versionOperandsAt,evalBind,sel,okBind]
      change (eval _ (Versions.wordQuery f _ _ _ _ defn) >>= _) = _
      have actual := (file_versions_compat ..).symm.trans (after src ws f sec.file.pos sec.file.len k defn room safe)
      change _ = (q.run.run src).map _ at actual
      rw [elected] at actual
      rw [show eval _ _ = _ from actual]
      change Except.ok (versionOperands defn (ss.map _)) = Except.ok _
      congr 1
      simp only [versionOperands,List.map_map]
      apply List.map_congr_left
      intro s hs
      obtain ⟨provider,off,u⟩ := s
      have h := values _ hs
      cases provider <;> cases d : defn <;>
        simp_all [valueAt,cell,update]⟩
end PackageOperands
