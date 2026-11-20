import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView.PathVersionNeeds

private theorem uncleared (src : ByteArray) (v : View) (r : PathNameRole) (addr : Nat) (name : Option ByteArray) :
    versionBytes src v r addr name {} = v.runtimeBytes (some r.layers) src addr 2 := by
  unfold versionBytes
  cases read : v.runtimeBytes (some r.layers) src addr 2 <;> rfl

/-- Stationary roots suffice. Reads can have distinct physical backing on the
    two sides; these are the actual elected symbol cells and halfwords. -/
theorem role_frame (old new : ByteArray) (v w : View) (a b : PathNameRole) (d : List Demand)
    (fmt : w.format = v.format) (names : b.symbols = a.symbols)
    (uses : b.uses = a.uses) (coords : roots b = roots a)
    (sym ver : Nat)
    (symRoot : dynamicValue (roots a) 6 "ambiguous import coordinate" "missing import coordinate" = .ok sym)
    (verRoot : dynamicValue (roots a) 0x6ffffff0 "ambiguous import coordinate" "missing import coordinate" = .ok ver)
    (cells : ∀ u ∈ a.uses, w.runtimeBytes (some b.layers) new (sym+u.2.2*v.format.symbol.size) v.format.symbol.size =
      v.runtimeBytes (some a.layers) old (sym+u.2.2*v.format.symbol.size) v.format.symbol.size)
    (versions : ∀ u ∈ a.uses, w.runtimeBytes (some b.layers) new (ver+u.2.2*2) 2 =
      v.runtimeBytes (some a.layers) old (ver+u.2.2*2) 2)
    (defs : localIndices new w b = localIndices old v a) :
    roleImports new w b d = roleImports old v a d := by
  rcases b with ⟨ext,pht,layers,rows,pool,symbols,strings,observed⟩
  change observed = a.uses at uses
  subst observed
  change symbols = a.symbols at names
  subst symbols
  unfold roleImports
  by_cases empty : a.uses.isEmpty = true
  · simp [empty]
  · simp [coords, fmt, symRoot, verRoot, defs, empty, bind, Except.bind, pure, Except.pure]
    apply congrArg (fun reader => collect a.uses reader (fun _ => localIndices old v a))
    funext u
    simp only [uncleared,cells u.val u.property, versions u.val u.property]

theorem local_absent (bs : ByteArray) (v : View) (r : PathNameRole)
    (absent : r.rows.filter (·.1 == 0x6ffffffc) = #[]) :
    localIndices bs v r = .ok [] := by
  simp [localIndices, absent, pure, Except.pure]

theorem no_uses (bs : ByteArray) (v : View) (r : PathNameRole) (d : List Demand)
    (empty : r.uses = #[]) : roleImports bs v r d = .ok #[] := by
  simp [roleImports, empty, pure, Except.pure]

end Patchelf.Elf.ClassView.PathVersionNeeds
