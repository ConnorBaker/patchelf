import RoleRead
open Patchelf Elf ClassView Fields
namespace Fields.Columns
def plannedWrites v p es := ((List.range (projected v p es).segments.size).map (progs v p es)).filterMap fun row =>
  if row .kind == 1 then some (row .flags &&& 2 != 0) else none
def DebugWritable (p : PlacementImage) (page : Nat) (layers : List LoadPages) (writes : List Bool) (debug : Debug) : Prop :=
  DebugAllowed p.format (p.staged.size+p.advance) page layers writes debug
def roleValues (p : PlacementImage) (base : Nat) (rows : Array Row) (refs : Refs) (ws : List World) :=
  roleResults p.format base rows refs ws
structure WorldProfile (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (d : Span) (rows : Array Row) (dy : Fin (projected v p es).segments.size) (ws : List World) (refs : Refs) : Prop where
  selected : phtWorlds (projected v p es) (progs v p es) .both=.ok ws
  declarations : Patchelf.Research.MipsGrowth.plannedExtents v p es=#[⟨progs v p es dy .address,d.len⟩]
  strings : refStrings m.payload rows=.ok refs
  each : ∀ world∈ws,
    pageOrigin world.2.1 ⟨progs v p es dy .address,d.len⟩=some d.pos ∧
    pageOrigin world.2.1 ⟨m.addr,m.file.len⟩=some m.file.pos ∧
    (∀ root∈world.2.2, root=(projected v p es).pht.pos) ∧
    DebugWritable p world.1 world.2.1 (plannedWrites v p es) (mipsDebugWord p.format (progs v p es dy .address) rows)

/-- Full existing MIPS role observer, including debugger write admissibility,
from the same source-planned page worlds and source row/pool resources. -/
theorem roleMeaning (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out)
    (d : Span) (rows : Array Row) (hr : RowProfile p m es d rows)
    {dy pi di : Fin (projected v p es).segments.size} (hd : Direct v p m es d rows dy pi di)
    (ws : List World) (refs : Refs) (resource : WorldProfile v p m es d rows dy ws refs) :
    (do let w ← view out; w.mipsRoles out false)=.ok (roleValues p (progs v p es dy .address) rows refs ws) := by
  obtain ⟨selected,decl,strings,each⟩ := resource
  let w := projected v p es
  obtain ⟨z,hz,size,_,_,_⟩ := image p m es hp
  rw [em] at hz; cases hz
  have program := phtFields v p m es hp g em
  have pr : (List.range w.segments.size).map (fun i => w.format.field out w.format.program (w.phBase i))=
      (List.range w.segments.size).map (progs v p es) := by
    apply List.map_congr_left; intro i hi; exact program ⟨i,List.mem_range.mp hi⟩
  have worldEq := worlds_congr w (fun i => w.format.field out w.format.program (w.phBase i)) (progs v p es) .both
    (fun i hi => program ⟨i,hi⟩)
  rw [fresh v p m es hp g em]
  apply rolesFrom w out ws (progs v p es dy .address) rows m.payload refs (worldEq.trans selected) strings
  intro world hw
  obtain ⟨od,op,roots,debug⟩ := each world hw
  refine ⟨?_,?_⟩
  · intro root hroot
    obtain ⟨active,pool⟩ := mappedRole v p m es hp g em d rows hr hd world.2.1 root (roots root hroot) decl od op
    exact ⟨active,m.addr,pool⟩
  · have flags : writesAt w out=plannedWrites v p es := by unfold writesAt plannedWrites; rw [pr]
    rw [flags,size]
    exact debug
/-- The original role observation and requested source-level comparison imply
success of the exact production readback guard on the actual emitted file. -/
theorem retainedRoles (src : ByteArray) (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out)
    (d : Span) (rows : Array Row) (hr : RowProfile p m es d rows)
    {dy pi di : Fin (projected v p es).segments.size} (hd : Direct v p m es d rows dy pi di)
    (ws : List World) (refs : Refs) (resource : WorldProfile v p m es d rows dy ws refs)
    (old : List (Nat × List (Debug × Refs))) (action : Refs → Refs)
    (original : (do let w ← view src; w.mipsRoles src false)=.ok old)
    (coherent : (old.all fun (page,roles) =>
      ((roleValues p (progs v p es dy .address) rows refs ws).lookup page).any fun actual =>
        actual == roles.map (fun (word,rs) => (word,action rs)))=true) :
    retainMipsRoles src out (some action)=.ok () := by
  have after := roleMeaning v p m es hp g em d rows hr hd ws refs resource
  have joined : (do let old : List (Nat × List (Debug × Refs)) ← (do let w ← view src; w.mipsRoles src false)
                    let new : List (Nat × List (Debug × Refs)) ← (do let w ← view out; w.mipsRoles out false)
                    need (old.all fun (entry : Nat × List (Debug × Refs)) => (new.lookup entry.1).any fun (actual : List (Debug × Refs)) =>
                      actual == entry.2.map (fun (pair : Debug × Refs) => (pair.1,action pair.2))) "MIPS mapped removal or debugger operand differs") = .ok () := by
    rw [original,after]
    simp only [bind,Except.bind,coherent,need,if_true,pure,Except.pure]
  unfold retainMipsRoles
  cases h : linuxMips32 src
  · rfl
  · simpa only [Option.isNone_some,Option.isSome_some,if_true,pure_bind,bind_assoc] using joined
end Fields.Columns

#print axioms Fields.Columns.roleMeaning

#print axioms Fields.Columns.retainedRoles

