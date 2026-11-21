import Patchelf.CLI.Flags
import ImportFrame
import RolePool
import StageModel
open Patchelf Elf CLI ClassView PathVersionNeeds StoredNeeded I386Image
namespace ImportPlacement
abbrev Packet := List (I386Startup × I386Uses)
abbrev Tags := Array (Nat × Nat)
abbrev useCount (uses : Array Use) := uses.foldl (fun n u => max n (u.2.2+1)) 0
abbrev relRead (v : View) (b : ByteArray) (ls : List LoadPages) (rs : Tags) :=
  v.observeRelocationRows b (some ls) rs (fun f _ t _ => i386ImportUses f t) false
structure Inputs (b : ByteArray) where
  v : View
  role : PathNameRole
  tables : Array (Array Use)
  ordered : role.uses = tables.flatten
  parse : view b = .ok v
  pages : v.i386Pages b = some role.layers
  pht : v.i386ProgramRoles b role.layers = .ok [role.phtOrigin,role.phtOrigin]
  ext : v.dynamicExtents b role.phtOrigin = #[role.extent]
  active : v.activeRuntimeRows b role.extent.pos role.extent.len (some role.layers) = .ok role.rows
  rel : relRead v b role.layers role.rows = .ok tables
  poolVA : Nat
  pool : v.mappedPool b role.layers role.rows = .ok (poolVA,role.pool)
  syms : Nat
  root : dynamicValue role.rows 6 "ambiguous SYMTAB" "missing SYMTAB" = .ok syms
  stride : dynamicValue role.rows 11 "ambiguous SYMENT" "missing SYMENT" = .ok v.format.symbol.size
  needed : role.uses.isEmpty = false
  fits : useCount role.uses*v.format.symbol.size ≤ b.size
  versioned : role.rows.any (·.1 == 0x6ffffff0) = true
  table : ByteArray
  read : v.runtimeBytes (some role.layers) b syms (useCount role.uses*v.format.symbol.size) = .ok table
  names : Array (Option ByteArray)
  spelled : StoredRunpath.names v.format table role.pool = .ok names

abbrev Inputs.raw (x : Inputs b) : PathNameRole :=
  {x.role with symbols := #[], strings := #[]}
abbrev Inputs.named (x : Inputs b) : PathNameRole :=
  {x.raw with symbols := #[x.names]}

set_option linter.unusedSimpArgs false in
theorem Inputs.result (x : Inputs b) (d : List Demand) (uses : Imports)
    (demands : PathVersionNeeds.role b x.v x.raw = .ok d)
    (imports : roleImports b x.v x.named d = .ok uses) :
    i386Imports b = .ok [(i386Startup d,Sum.inr uses),(i386Startup d,Sum.inr uses)] := by
  rcases x with ⟨v,⟨ext,origin,ls,rs,pool,sym,str,us⟩,tables,order,pv,pg,pr,de,ac,rr,pa,po,sa,sr,st,ne,fit,ver,tab,tr,ns,nr⟩
  dsimp only at order; subst us
  dsimp only [Inputs.raw,Inputs.named] at demands imports
  unfold i386Imports
  dsimp only [relRead] at *
  have singleton {α : Sort _} (a : Span) (yes : Span → α) (no : Array Span → α) :
      CLI.i386Imports.match_1 (fun _ => α) #[a] yes no = yes a := rfl
  have step {α β : Type} (x : α) (k : α → Except String β) :
      (Except.ok x >>= k) = k x := rfl
  have twice {α β : Type} (x : α) (f : α → Except String β) (y : β) (h : f x = .ok y) :
      [x,x].mapM f = .ok [y,y] := by simp [List.mapM_cons,h,bind,Except.bind,pure,Except.pure]
  rw [pv]; simp (config := {iota := false}) only [step]; rw [pg]; dsimp only; rw [pr]; simp (config := {iota := false}) only [step]
  apply twice
  rw [de]
  rw [singleton ext]
  rw [ac]; simp (config := {iota := false}) only [step]; rw [rr]; simp (config := {iota := false}) only [step]; rw [po]; simp (config := {iota := false}) only [step]
  rw [demands]; simp (config := {iota := false}) only [step,ne,if_false,Bool.false_eq_true]; rw [sr]; simp (config := {iota := false}) only [step]; rw [st]
  simp [useCount] at fit tr
  simp [need,fit,tr,nr,ver,imports,bind,Except.bind,pure,Except.pure]
end ImportPlacement
