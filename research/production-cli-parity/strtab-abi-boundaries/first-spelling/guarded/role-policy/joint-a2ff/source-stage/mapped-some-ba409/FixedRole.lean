import OnePerKind
import CompleteRows
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder FirstStage
namespace ChangedRole
def originalRows (hash p sy n : Nat) : Array Row :=
  #[(0x6ffffef5,hash),(5,p),(6,sy),(10,n),(11,24)]
def newRows (hash p sy n code : Nat) := (originalRows hash p sy n).push (code,1)

theorem oldStrings (pool : ByteArray) (h p s n : Nat) :
    pathRoleStrings pool (originalRows h p s n) = .ok #[] := by
  rw [role_eq]
  simp [originalRows,scan,List.foldlM_cons,pathStringTag,Pure.pure,Except.pure,Bind.bind,Except.bind]

theorem refAtOne (pool path : ByteArray) (h p s n : Nat) (mode : Bool)
    (spelling : (StringTable.mk pool).lookup 1 = some path) :
    pathRoleStrings pool (newRows h p s n (pathCode mode)) = .ok #[(pathCode mode,some path)] :=
  setLast pool _ #[] (oldStrings _ _ _ _ _) _ _ spelling mode

theorem nullSymbol (pool : ByteArray) :
    StoredRunpath.names little (writeArray Symbol.write #[zeroSym]) pool = .ok #[none] := by
  have size : (writeArray Symbol.write #[zeroSym]).size / little.symbol.size = 1 := by decide
  have name : little.field (writeArray Symbol.write #[zeroSym]) little.symbol 0 .name = 0 := by
    change little.read _ 0 4 = 0
    let tab := writeArray Symbol.write #[zeroSym]
    have z (i : Nat) : (tab[i]?).getD 0 = 0 := by
      change (tab.data[i]?).getD 0 = 0
      cases enough : tab.data[i]? with
      | none => rfl
      | some val =>
        obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp enough
        exact eq ▸ (eq_of_beq (Array.all_eq_true.mp zeroEncoding i hi))
    change little.read tab 0 4 = 0
    simp [Format.read,Format.digit,List.range',List.foldl,z]
  unfold StoredRunpath.names
  rw [size]
  simp only [Array.mapM_eq_mapM_toList,Array.toList_range,show List.range 1 = [0] from rfl,List.mapM_cons,List.mapM_nil,Nat.zero_mul,name,beq_self_eq_true,if_true,pure_bind]
  rfl

def roleAt (area : Span) (pool : ByteArray) (rows : Array Row) (refs : PathStrings) :
    PathNameRole := ⟨area,0,[],rows,pool,#[],refs⟩
def single (v : View) (r : PathNameRole) : PathNameSource := ⟨v,#[#[none]],#[r],[]⟩

theorem modelPolicy (v₀ v₁ : View) (a b : Span) (pool₀ pool₁ path : ByteArray)
    (h₀ p₀ s₀ n₀ h₁ p₁ s₁ n₁ : Nat) (mode : Bool) :
    let before := single v₀ (roleAt a pool₀ (originalRows h₀ p₀ s₀ n₀) #[])
    let after := single v₁ (roleAt b pool₁ (newRows h₁ p₁ s₁ n₁ (pathCode mode)) #[(pathCode mode,some path)])
    MappedPathSet.normalize after.meaning = MappedPathSet.setMeaning before.meaning path mode ∨ path.isEmpty := by
  intro before after
  cases empty : path.isEmpty
  · left
    cases mode <;> simp [MappedPathSet.normalize,MappedPathSet.setMeaning,MappedPathSet.mapStrings,
      MappedPathSet.paths,PathNameSource.meaning,before,after,single,roleAt,pathCode,pathTag,empty]
  · exact .inr rfl
theorem policyEq (v₀ v₁ : View) (a b : Span) (pool₀ pool₁ path : ByteArray)
    (h₀ p₀ s₀ n₀ h₁ p₁ s₁ n₁ : Nat) (mode : Bool) :
    let before := single v₀ (roleAt a pool₀ (originalRows h₀ p₀ s₀ n₀) #[])
    let after := single v₁ (roleAt b pool₁ (newRows h₁ p₁ s₁ n₁ (pathCode mode)) #[(pathCode mode,some path)])
    MappedPathSet.policies after = MappedPathSet.policies before := by
  cases mode <;> simp [MappedPathSet.policies,single,roleAt,originalRows,newRows,pathCode]
end ChangedRole
