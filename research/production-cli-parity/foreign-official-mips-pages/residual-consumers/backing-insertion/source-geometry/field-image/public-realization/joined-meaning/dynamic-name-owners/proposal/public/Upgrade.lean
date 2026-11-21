import UniformNames
import Realize
open Patchelf Elf ClassView Fields Fields.Columns Fields.VersionGrowth
namespace Patchelf.Research.Growth
abbrev Upgrade (x : Ready src raw page force) :=
  (ver : Common x.choice.plan (SelectedOuter.priorversions src) SelectedOuter.priorversions) →
    Common x.choice.plan (mipsGrowthVersions src (some ((if force then 15 else 29),InterpSection.visible raw))) (fun out => mipsGrowthVersions out none)

/-- Physical owner facts already selected by originalRoles and the stationary
    original name readings supply the strengthened observer of the same plan. -/
def upgrade (x : Ready src raw page force) (edit : RowEdit x)
    (before : pathRoleStrings (x.early.pool.file.bytes src) x.early.rows=.ok names)
    (kept : ∀ r∈x.early.rows, ∀ n, pathTag r.1=false → pathStringTag r.1=true →
      (StringTable.mk (x.early.pool.file.bytes src)).lookup r.2=some n →
      (StringTable.mk (x.o.pool.file.bytes x.b)).lookup r.2=some n)
    (selected : SelectedOuter.priorWorlds (projected x.o.v x.choice.plan (extractWords x.choice.plan.operations.writes.toList)) (progs x.o.v x.choice.plan (extractWords x.choice.plan.operations.writes.toList)) .both=.ok ws)
    (original : SelectedOuter.priorWorlds x.o.v (fun i => x.o.v.format.field src x.o.v.format.program (x.o.v.phBase i)) .both=.ok ows)
    (oldeach : ∀ world∈ows, ∀ root∈world.2.2,
      x.o.v.mappedDynamic src world.2.1 root=.ok (x.early.dyn.addr,x.early.rows) ∧
      x.o.v.mappedPool src world.2.1 x.early.rows=.ok (x.early.pool.addr,x.early.pool.file.bytes src))
    : (let m := x.o.move x.b raw
     let p := x.choice.plan
     let es := extractWords p.operations.writes.toList
     let va := progs x.o.v p es x.roles.dyn .address
     let d := x.o.dyn.file
     Patchelf.Research.MipsGrowth.plannedExtents x.o.v p es=#[⟨va,d.len⟩] ∧
       ∀ world∈ws, pageOrigin world.2.1 ⟨va,d.len⟩=some d.pos ∧ pageOrigin world.2.1 ⟨m.addr,m.file.len⟩=some m.file.pos ∧
       ∀ root∈world.2.2, root=(projected x.o.v p es).pht.pos) → Upgrade x := by
  intro geometry ver
  let mode := if force then 15 else 29
  let text := InterpSection.visible raw
  let wanted := names.map (requestName mode text)
  refine ⟨withNames wanted ver.val,uniform src x.o.v (some (mode,text)) wanted x.original original ver.property.1 ?_ ?_,?_⟩
  · intro world mem root member role r
    obtain ⟨hd,hp⟩ := oldeach world mem root member
    obtain ⟨dyn,pool⟩ := roleFields hd hp r
    simp only [dyn,pool,readNames,before,bind,Except.bind]; rfl
  · intro d st hd hp
    cases hd.symm.trans x.early.hd; cases hp.symm.trans x.early.hp
    simp only [x.early.hr,readNames,before,bind,Except.bind]; rfl
  · intro out em
    let p := x.choice.plan
    let es := extractWords p.operations.writes.toList
    let m := x.o.move x.b raw
    let v := x.o.v
    let w := projected v p es
    have parsed := fresh v p m es x.choice.profile x.roles.geometry em
    have newRead : pathRoleStrings m.payload x.roles.rows=.ok wanted := by
      rw [show m.payload=(x.o.pool.file.bytes x.b)++raw.push 0 from rfl,edit]
      exact nineRows _ _ raw x.early.rows mode m.addr m.file.len (by cases force <;> simp [mode]) before kept
    have ws' := (Columns.worlds v p m es x.choice.profile x.roles.geometry em).trans selected
    rw [parsed] at ws'
    apply uniform out w none wanted parsed ws' (ver.property.2 out em)
    · intro world member root mr role rr
      obtain ⟨od,op,canonical⟩ := geometry.2 world member
      obtain ⟨dyn,pool⟩ := mappedRole v p m es x.choice.profile x.roles.geometry em _ _ x.roles.active x.roles.mapped
        _ _ (canonical _ mr) geometry.1 od op
      obtain ⟨d,s⟩ := roleFields dyn pool rr
      simp only [readNames,d,s,newRead,bind,Except.bind]; rfl
    · intro d st hd hs
      obtain ⟨i,old,ord⟩ := x.roles.dynamic.index
      obtain ⟨j,old2,pt⟩ := x.roles.strings.index
      have dep := named_at _ _ _ _ x.choice.profile x.roles.geometry em _ x.roles.names ".dynamic" i old ord
      have pool := named_at _ _ _ _ x.choice.profile x.roles.geometry em _ x.roles.names ".dynstr" j old2 pt
      rw [parsed] at dep pool
      change w.section out ".dynamic"=.ok x.o.dyn at dep
      change w.section out ".dynstr"=.ok x.roles.pool at pool
      cases hd.symm.trans dep; cases hs.symm.trans pool
      have decoded : w.format.rows out x.o.dyn.file=.ok x.roles.rows := activeRows p m es x.choice.profile em _ _ x.roles.active
      obtain ⟨_,ok,_,stored,_,_⟩ := image p m es x.choice.profile
      rw [em] at ok; cases ok
      have payload : x.roles.pool.file.bytes out=m.payload := by rw [x.roles.moved]; exact stored
      simp only [decoded,payload,readNames,newRead,bind,Except.bind]; rfl
end Patchelf.Research.Growth
