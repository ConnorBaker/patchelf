import WorldMeaning
import PathRefs
open Patchelf Elf ClassView Fields
namespace Fields.Columns
def worldShape (ws : List World) := ws.map fun w => (w.1,w.2.2.length)
def roster : List (Nat×Nat) := [(65536,2),(32768,2),(16384,2),(8192,2),(4096,2)]
theorem results_shape (f : Format) (base : Nat) (rows : Array Row) (refs : Refs) (ws : List World) :
    roleResults f base rows refs ws=(worldShape ws).map (fun (page,n) => (page,List.replicate n (mipsDebugWord f base rows,refs))) := by
  simp [roleResults,worldShape,List.map_map,List.map_const']
local instance : ReflBEq ByteArray where
  rfl := by intro a; change (a.data==a.data)=true; exact BEq.rfl
 theorem roster_effect (f f' : Format) (base base' : Nat) (rows rows' : Array Row)
    (refs : Refs) (action : Refs → Refs) (old new : List World)
    (a : worldShape old=roster) (b : worldShape new=roster)
    (debug : mipsDebugWord f base rows=mipsDebugWord f' base' rows') :
    ((roleResults f base rows refs old).all fun (page,rs) =>
      ((roleResults f' base' rows' (action refs) new).lookup page).any fun actual =>
        actual==rs.map (fun (d,r)=>(d,action r)))=true := by
  rw [results_shape,results_shape,a,b,debug]
  simp [roster,List.replicate_succ,List.lookup]
structure OriginalRoles (src : ByteArray) (v : View) (ws : List World) (base : Nat)
    (rows : Array Row) (pool : ByteArray) (refs : Refs) : Prop where
  parsed : view src=.ok v
  selected : phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both=.ok ws
  strings : refStrings pool rows=.ok refs
  each : ∀ world∈ws,
    (∀ root∈world.2.2, v.mappedDynamic src world.2.1 root=.ok (base,rows) ∧
      ∃ addr, v.mappedPool src world.2.1 rows=.ok (addr,pool)) ∧
    DebugAllowed v.format src.size world.1 world.2.1 (writesAt v src) (mipsDebugWord v.format base rows)

theorem pathRetained (src : ByteArray) (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out)
    (d : Span) (rows : Array Row) (hr : RowProfile p m es d rows)
    {dy pi di : Fin (projected v p es).segments.size} (hd : Direct v p m es d rows dy pi di)
    (oldView : View) (oldWorlds newWorlds : List World) (base : Nat) (oldRows : Array Row)
    (pool copied text : ByteArray) (refs : Refs) (mode : Nat)
    (original : OriginalRoles src oldView oldWorlds base oldRows pool refs)
    (tag : mode=15 ∨ mode=29)
    (kept : ∀ r∈oldRows, ∀ name, pathTag r.1=false → stringRefTag r.1=true →
      (StringTable.mk pool).lookup r.2=some name → (StringTable.mk copied).lookup r.2=some name)
    (payload : m.payload=copied++text.push 0)
    (rowEdit : rows=oldRows.map (pathRow copied.size mode m.addr m.file.len))
    (selected : phtWorlds (projected v p es) (progs v p es) .both=.ok newWorlds)
    (declarations : Patchelf.Research.MipsGrowth.plannedExtents v p es=#[⟨progs v p es dy .address,d.len⟩])
    (each : ∀ world∈newWorlds,
      pageOrigin world.2.1 ⟨progs v p es dy .address,d.len⟩=some d.pos ∧
      pageOrigin world.2.1 ⟨m.addr,m.file.len⟩=some m.file.pos ∧
      (∀ root∈world.2.2, root=(projected v p es).pht.pos) ∧
      DebugWritable p world.1 world.2.1 (plannedWrites v p es) (mipsDebugWord p.format (progs v p es dy .address) rows))
    (oldShape : worldShape oldWorlds=roster) (newShape : worldShape newWorlds=roster)
    (debug : mipsDebugWord oldView.format base oldRows=mipsDebugWord p.format (progs v p es dy .address) rows) :
    retainMipsRoles src out (some (fun rs => rs.map (pathRef mode ((StringTable.findNullFrom text 0 0).getD text))))=.ok () := by
  have newStrings : refStrings m.payload rows=.ok (refs.map (pathRef mode ((StringTable.findNullFrom text 0 0).getD text))) := by
    rw [payload,rowEdit]
    exact path_refs_to pool copied text oldRows mode m.addr m.file.len tag original.strings kept
  let resource : WorldProfile v p m es d rows dy newWorlds (refs.map (pathRef mode ((StringTable.findNullFrom text 0 0).getD text))) :=
    ⟨selected,declarations,newStrings,each⟩
  have seen := rolesFrom oldView src oldWorlds base oldRows pool refs original.selected original.strings original.each
  have oldRead : (do let w ← view src; w.mipsRoles src false)=.ok (roleResults oldView.format base oldRows refs oldWorlds) := by
    rw [original.parsed]; exact seen
  exact retainedRoles src v p m es hp g em d rows hr hd newWorlds _ resource _ _ oldRead
    (roster_effect oldView.format p.format base _ oldRows rows refs (fun rs => rs.map (pathRef mode ((StringTable.findNullFrom text 0 0).getD text))) oldWorlds newWorlds oldShape newShape debug)
end Fields.Columns
#print axioms Fields.Columns.pathRetained
