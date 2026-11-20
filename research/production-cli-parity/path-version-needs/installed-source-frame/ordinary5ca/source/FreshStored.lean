import StoredVersion
import SelectedSections
import SelectedRole
import CountsForRows
import RoleOutcome
import ImportJoin
open Patchelf.Elf ClassView StoredNeeded MappedPathSet VersionSupport
open Patchelf.Research Soname PathPublication RuntimePathStop NameWalk
namespace VersionSupport
set_option synthInstance.maxSize 4096
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private def sumCode : Except String Nat → String ⊕ Nat
  | .error e => .inl e
  | .ok n => .inr n
private local instance : DecidableEq (Except String Nat) := fun a b =>
  decidable_of_iff (sumCode a = sumCode b) (by cases a <;> cases b <;> simp [sumCode])

abbrev Effects := (Array (Nat × Option ByteArray) × Rs) × Rs × Except String Nat × Rs × Rs × Rs
local instance : DecidableEq Effects := by unfold Effects NameWalk.Rs; infer_instance
def capture (f : Rs → PathStrings → PathStrings × Rs) (rows : Rs) (refs : PathStrings) : Effects :=
  (f rows refs,rows.filter (·.1 == 0x6ffffffe),dynamicValue rows 6 "ambiguous object symbols" "missing object symbols",rows.filter (fun w => !pathTag w.1),rows.filter (fun row => row.1 == 6 || row.1 == 0x6ffffff0),rows.filter (·.1 == 0x6ffffffc))

abbrev KeyPlus := List LoadPages × DeclaredSymbolNames × ((Span × ByteArray) × Uses) × Effects
def projectWorlds (fn : KeyPlus → β) (result : List (Nat × List KeyPlus)) :=
  result.map fun (page,rs) => (page,rs.map fn)
abbrev symbolKeys (s : PathNameSource) := s.worlds.map fun w =>
  (w.1,w.2.map fun (r : PathNameRole) => (r.extent,r.layers,r.symbols,dynamicValue r.rows 6 "ambiguous object symbols" "missing object symbols",r.rows.filter (fun w => !pathTag w.1)))

private instance (pool : ByteArray) (r : Nat × Nat) : Decidable (PlanName.Well pool r) := by
  unfold PlanName.Well; infer_instance

def plannedRole (text : ByteArray) (force : Bool) (choices : Choices text) :
    RoleJudge (capture (RoleOutcome.left text force)) (capture RoleOutcome.right) := fun valueCell pool other rs next old new read get => do
  let tag := if force then 15 else 29
  let ⟨notEmpty⟩ ← demand (text.isEmpty = false) "requires a nonempty stored spelling"
  let ⟨samePool⟩ ← demand (other = pool) "stored assignment requires equal pool"
  let k := rs.findIdx (fun r => pathTag r.1)
  let pre := rs.toList.take k
  let post := rs.toList.drop (k+1)
  let some (oldTag,j) := rs[k]? | throw "missing source path"
  let cell ← valueCell k
  let ⟨original⟩ ← demand (rs = PlanName.rows pre post oldTag j) "source row shape"
  let ⟨oldPath⟩ ← demand (pathTag oldTag = true) "missing original path"
  let ⟨valid⟩ ← demand (∀ r ∈ pre ++ post, PlanName.Well pool r ∧ pathTag r.1 = false) "unsupported retained string row"
  let some entry := choices.entries.attach.find? (fun e => e.val.1.field == cell && e.val.1.counted.isNone && e.val.1.pool.bytes == pool)
    | throw "no assigned spelling in this role"
  let index := entry.val.2
  let ⟨replacement⟩ ← demand (next = PlanName.rows pre post tag index) "scalar fields disagree with assigned row"
  let ⟨code⟩ ← demand (entry.val.1.counted = none ∧ entry.val.1.pool.bytes = pool)
    "missing chosen numeric code"
  have name := choices.exactName _ _ entry.property code.1
  have table : entry.val.1.pool = ⟨pool⟩ := by cases hp : entry.val.1.pool with
    | mk b => have same := code.2; rw [hp] at same; exact congrArg StringTable.mk same
  have lookup : (StringTable.mk pool).lookup index = some text := by simpa only [index,table] using name
  have path : pathTag tag = true := by cases force <;> rfl
  have equation := PlanName.atIndex lookup path oldPath valid (original ▸ read) (samePool ▸ replacement ▸ get)
  let ⟨metaSame⟩ ← demand ((RoleOutcome.policy rs old,rs.filter (·.1 == 0x6ffffffe),dynamicValue rs 6 "ambiguous object symbols" "missing object symbols",rs.filter (fun r => !pathTag r.1),rs.filter (fun row => row.1 == 6 || row.1 == 0x6ffffff0),rs.filter (·.1 == 0x6ffffffc)) =
    (RoleOutcome.policy next new,next.filter (·.1 == 0x6ffffffe),dynamicValue next 6 "ambiguous object symbols" "missing object symbols",next.filter (fun r => !pathTag r.1),next.filter (fun row => row.1 == 6 || row.1 == 0x6ffffff0),next.filter (·.1 == 0x6ffffffc))) "changed retained numeric metadata"
  return ⟨by
    simp only [capture,RoleOutcome.left,RoleOutcome.right,notEmpty,Bool.false_and,Bool.false_eq_true,if_false,equation.1,equation.2]
    obtain ⟨policy,rest⟩ := Prod.mk.inj metaSame
    rw [policy,rest]⟩

def fresh (src text : ByteArray) (force : Bool) :
    Except String {rec : PathNameSource × Words × PathVersionNeeds.Meaning //
      let s := rec.1; let ws := rec.2.1; let meaning := rec.2.2
      pathNameSource src = .ok (some s) ∧ src ≠ emit src ws ∧
      MappedPathSet.stored src s (if force then 15 else 29) text = .ok (emit src ws) ∧
      retainRuntimeRelocations src (emit src ws) = .ok () ∧
      ∃ t, pathNameSource (emit src ws) = .ok (some t) ∧ t.view = s.view ∧ t.linked.map (·.extent) = s.linked.map (·.extent) ∧ symbolKeys t = symbolKeys s ∧
      normalize t.meaning = setMeaning s.meaning text force ∧ policies t = policies s ∧
      PathVersionNeeds.atSource src s = .ok meaning ∧ PathVersionNeeds.atSource (emit src ws) t = .ok meaning ∧
      PathVersionNeeds.check src s (emit src ws) t = .ok ()} := do
  let ⟨(s,ws,meaning,choices),input,different,written,reloc,frame,views,old,_⟩ ← pickedVersion src text force
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨imports⟩ ← sourceImports src ws s
  let ⟨bindings,ib⟩ ← marked (PathVersionNeeds.importsAt src s meaning)
  let fixed ← fixedPair v src ws hv (views.trans hv)
  let some r := s.worlds.head? >>= (·.2.head?) | throw "missing elected role for count"
  let n := r.rows.size
  let L := capture (RoleOutcome.left text force)
  let R := capture RoleOutcome.right
  let ⟨sections⟩ ← qualifySectionsText L R n v src ws (plannedRole text force choices)
  let ⟨roles⟩ ← collect (fun (w : World) => collect (fun o =>
    rolePairWithPool Prod.mk L R n v src ws (countsForRows v src ws) w.2.1 o (plannedRole text force choices)) w.2.2) fixed.worlds
  return ⟨(s,ws,meaning),input,different,written,reloc,by
    obtain ⟨_,_,before,after,a,t,rfl,rfl,va,vt,syms,links,worlds⟩ :=
      RoleWalk.reads_with_pool Prod.mk L R fixed.source fixed.output sections.toSectionsKeep sections.text roles
    obtain rfl := Option.some.inj (Except.ok.inj (before.symm.trans input))
    have ln := congrArg (Array.map (fun (e : Span × Effects) => e.2.1)) links
    have lext := congrArg (Array.map Prod.fst) links
    have wn := congrArg (projectWorlds (fun x => (x.2.1,x.2.2.2.1))) worlds
    have kv := congrArg (projectWorlds (fun x => (x.1,x.2.2.2.2.1,x.2.2.1.1.2))) worlds
    have sk := congrArg (projectWorlds (fun x => (x.2.2.1.1.1,x.1,x.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1))) worlds
    have ik := congrArg (projectWorlds (fun x => (x.1,x.2.1,x.2.2.1.2,x.2.2.2.2.2.2.2))) worlds
    simp only [RoleWalk.extentLinks,Array.map_map,Function.comp_def,L,R,capture] at ln
    simp only [RoleWalk.extentLinks,Array.map_map,Function.comp_def] at lext
    simp only [projectWorlds,RoleWalk.poolWorlds,RoleWalk.poolRoles,List.map_map,Function.comp_def,L,R,capture] at wn kv sk ik
    have effects := RoleOutcome.effects syms ln wn
    have aft := importsTransport a t meaning imports (vt.trans va.symm) (show importKeys t = importKeys a from ik.symm)
    have ver := reopened frame old (vt.trans va.symm) (show keys t = keys a from kv.symm) ib (aft.trans ib)
    exact ⟨t,after,vt.trans va.symm,lext.symm,sk.symm,effects.1,effects.2,old,ver⟩⟩
end VersionSupport
#print axioms VersionSupport.fresh
