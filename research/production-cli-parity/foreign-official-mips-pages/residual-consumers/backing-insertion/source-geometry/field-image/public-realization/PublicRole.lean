import PublicVersion
import PathRoles
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
private instance (f sz pg layers writes d) : Decidable (DebugAllowed f sz pg layers writes d) := by unfold DebugAllowed; split <;> infer_instance
private instance (p pg layers writes d) : Decidable (DebugWritable p pg layers writes d) := by unfold DebugWritable; infer_instance
def originalRoles (x : Ready src raw page) : Except String (PLift (∀ out, x.choice.plan.emit=.ok out →
    retainMipsRoles src out (some (action raw))=.ok ())) := do
  let v := x.o.v
  let p := x.choice.plan
  let es := extractWords p.operations.writes.toList
  let m := x.o.move x.b raw
  let w := projected v p es
  let r := x.roles
  let d := x.o.dyn.file
  let base := x.early.dyn.addr
  let rs := x.early.rows
  let old := x.early.pool.file.bytes src
  let copied := x.o.pool.file.bytes x.b
  let va := progs v p es r.dyn .address
  let ⟨ws,selected⟩ ← observe (phtWorlds w (progs v p es) .both)
  let ⟨ows,was⟩ ← observe (phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both)
  let ⟨refs,spelling⟩ ← observe (refStrings old rs)
  let ⟨original⟩ ← evidence "original MIPS page origins" (∀ world∈ows,
    (∀ root∈world.2.2, v.mappedDynamic src world.2.1 root=Except.ok (base,rs) ∧ v.mappedPool src world.2.1 rs=Except.ok (x.early.pool.addr,old)) ∧
    DebugAllowed v.format src.size world.1 world.2.1 (writesAt v src) (mipsDebugWord v.format base rs))
  let ⟨planned⟩ ← evidence "source-planned MIPS page origins" (∀ world∈ws,
    pageOrigin world.2.1 ⟨va,d.len⟩=some d.pos ∧ pageOrigin world.2.1 ⟨m.addr,m.file.len⟩=some m.file.pos ∧
    (∀ root∈world.2.2, root=w.pht.pos) ∧
    DebugWritable p world.1 world.2.1 (plannedWrites v p es) (mipsDebugWord p.format va r.rows))
  let ⟨facts⟩ ← evidence "source profile of page counts, DYNAMIC extent, debug referent or retargeted rows" (
    worldShape ows=roster ∧ worldShape ws=roster ∧ Patchelf.Research.MipsGrowth.plannedExtents v p es=#[⟨va,d.len⟩] ∧
    mipsDebugWord v.format base rs=mipsDebugWord p.format va r.rows ∧ r.rows=rs.map (pathRow copied.size 15 m.addr m.file.len))
  have h : OriginalRoles src v ows base rs old refs := ⟨x.original,was,spelling,fun world mem =>
    ⟨fun root hr => ⟨((original world mem).1 root hr).1,x.early.pool.addr,((original world mem).1 root hr).2⟩,(original world mem).2⟩⟩
  return ⟨fun _ em => pathRetained src v p m es x.choice.profile r.geometry em d r.rows r.active r.mapped
    v ows ws base rs old copied raw refs 15 h (Or.inl rfl)
    (fun row mem _ nonPath isRef eq => (x.roots row mem nonPath isRef).symm.trans eq)
    rfl facts.2.2.2.2 selected facts.2.2.1 planned facts.1 facts.2.1 facts.2.2.2.1⟩

/-- Qualification reads the original source and its ordered scalar and placement
resources. No output is emitted or checked here. -/
def qualifyPublic (src raw : ByteArray) (page : Nat) : Except String (Qualified src raw page) := do
  let x ← ready src raw page
  let ⟨mapped⟩ ← originalRoles x
  qualifyOthers x mapped

def pathFromSource (src raw : ByteArray) (page : Nat) :
    Except String ((x : Ready src raw page) × {out // Realizes x out}) := do
  let admitted ← qualifyPublic src raw page
  return ⟨admitted.toReady,realize admitted⟩
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.pathFromSource
