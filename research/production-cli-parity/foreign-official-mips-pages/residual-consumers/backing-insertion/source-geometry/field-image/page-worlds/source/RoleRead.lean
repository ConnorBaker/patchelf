import WorldRole
open Patchelf Elf ClassView Fields
namespace Fields.Columns
abbrev World := Nat × List LoadPages × List Nat
abbrev Debug := Option (Nat × Nat)
abbrev Refs := Array (Nat × ByteArray)
def writesAt (v : View) (b : ByteArray) :=
  ((List.range v.segments.size).map fun i => v.format.field b v.format.program (v.phBase i)).filterMap fun row =>
    if row .kind == 1 then some (row .flags &&& 2 != 0) else none
def DebugAllowed (f : Format) (size page : Nat) (layers : List LoadPages) (writes : List Bool) (debug : Debug) : Prop :=
  match debug with
  | none => True
  | some (_,addr) =>
    (addr % f.word == 0 && addr+f.word ≤ 256^f.word && (List.range f.word).all fun i =>
      match initialByte (layers.zipWith (fun layer allowed => {layer with readable:=allowed}) writes) (addr+i) with
      | .missing => false | .zero => true | .file offset => offset < Layout.roundUp size page)=true
def roleResults (f : Format) (base : Nat) (rows : Array Row) (refs : Refs) (ws : List World) :=
  ws.map fun world => (world.1,world.2.2.map fun _ => (mipsDebugWord f base rows,refs))
private theorem mapM_ok (xs : List α) (f : α → Except String β) (val : α → β)
    (each : ∀ x∈xs, f x=.ok (val x)) : xs.mapM f=.ok (xs.map val) := by
  have each' : ∀ x∈xs, f x=pure (val x) := each
  have h := congrArg (fun ys : List (Except String β) => ys.mapM id) (List.map_congr_left each')
  simpa [Function.comp_def] using h

/-- One actual MIPS role interpretation, reusable before and after placement. -/
theorem rolesFrom (v : View) (b : ByteArray) (ws : List World) (base : Nat) (rows : Array Row) (pool : ByteArray) (refs : Refs)
    (selected : phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both=.ok ws)
    (strings : refStrings pool rows=.ok refs)
    (each : ∀ world∈ws,
      (∀ root∈world.2.2, v.mappedDynamic b world.2.1 root=.ok (base,rows) ∧
        ∃ addr, v.mappedPool b world.2.1 rows=.ok (addr,pool)) ∧
      DebugAllowed v.format b.size world.1 world.2.1 (writesAt v b) (mipsDebugWord v.format base rows)) :
    v.mipsRoles b false=.ok (roleResults v.format base rows refs ws) := by
  unfold View.mipsRoles
  simp only [Bool.false_and,Bool.false_eq_true,if_false,pure_bind]
  rw [selected]
  simp only [bind,Except.bind]
  unfold roleResults
  apply mapM_ok
  intro world hw
  obtain ⟨roots,debug⟩ := each world hw
  generalize loop : List.mapM (m:=Except String) (β:=Debug × Refs) _ world.2.2 = result
  have good : result=.ok (world.2.2.map fun _ => (mipsDebugWord v.format base rows,refs)) := by
    rw [←loop]; apply mapM_ok
    intro root hroot
    obtain ⟨active,addr,poolRead⟩ := roots root hroot
    have nonempty : (v.dynamicExtents b root).isEmpty=false := by
      rw [Array.isEmpty_eq_false_iff]
      intro empty
      unfold View.mappedDynamic at active
      rw [empty] at active
      change Except.error "expected one runtime DYNAMIC" = Except.ok (base,rows) at active
      cases active
    change v.readDynamicExtent b (some world.2.1) (v.dynamicExtents b root) "expected one runtime DYNAMIC"=_ at active
    simp only [nonempty,Bool.false_eq_true,if_false,active,poolRead,strings]
    cases db : mipsDebugWord v.format base rows with
    | none => rfl
    | some pair =>
      rcases pair with ⟨tag,addr⟩
      have allowed := debug
      simp only [DebugAllowed,db,writesAt] at allowed
      simp only []
      unfold need
      split
      · rename_i err hx
        split at hx
        · cases hx
        · rename_i no
          exact False.elim (no allowed)
      · rfl
  rw [good]; rfl
end Fields.Columns
#print axioms Fields.Columns.rolesFrom
