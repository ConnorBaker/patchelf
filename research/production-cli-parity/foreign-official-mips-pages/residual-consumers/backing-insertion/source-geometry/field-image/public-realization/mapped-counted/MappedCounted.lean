import PublicFile
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
def pathCells (pool : ByteArray) (rows : Array Row) (count : Nat) :=
  (rows.filter fun r => pathTag r.1).map fun r => pool.extract r.2 (r.2+count+1)

def countedAt (v : View) (b : ByteArray) (count : Nat) (loads : List LoadPages) (root : Nat) := do
  let (_,rows) ← v.mappedDynamic b loads root
  let (_,pool) ← v.mappedPool b loads rows
  return pathCells pool rows count

def countedWorlds (b : ByteArray) (count : Nat) := (do
  let v ← view b
  let ws ← phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both
  ws.mapM fun (page,loads,roots) => do
    return (page,← roots.mapM (countedAt v b count loads)) : Except String _)
private theorem pass (xs : List α) (f : α → Except String β) (g : α → β)
    (ok : ∀ x∈xs, f x=pure (g x)) : xs.mapM f=.ok (xs.map g) := by
  have eq := congrArg (fun ys : List (Except String β) => ys.mapM id) (List.map_congr_left ok)
  simpa [Function.comp_def] using eq

private theorem accepted {k : α → Except String β} (h : r >>= k = .ok x) : ∃ a, r=.ok a ∧ k a=.ok x := by
  cases e : r <;> simp_all [bind,Except.bind]

private theorem seenCells (x : Ready src raw page) (em : x.choice.plan.emit=.ok out) :
    countedPaths out raw.size=.ok (pathCells (x.o.move x.b raw).payload x.roles.rows raw.size) := by
  let p := x.choice.plan
  let m := x.o.move x.b raw
  let es := extractWords p.operations.writes.toList
  let w := projected x.o.v p es
  have opened := fresh x.o.v p m es x.choice.profile x.roles.geometry em
  obtain ⟨i,h,idx⟩ := x.roles.dynamic.index
  have d := named_at _ _ _ _ x.choice.profile x.roles.geometry em _ x.roles.names ".dynamic" i h idx
  obtain ⟨j,h',idx'⟩ := x.roles.strings.index
  have s := named_at _ _ _ _ x.choice.profile x.roles.geometry em _ x.roles.names ".dynstr" j h' idx'
  rw [opened] at d s
  change w.section out ".dynamic"=.ok x.o.dyn at d
  change w.section out ".dynstr"=.ok x.roles.pool at s
  have typed : (x.o.dyn.kind==6 && x.roles.pool.kind==3 && w.sections[x.o.dyn.link]? == some x.roles.pool)=true := by
    have link : (w.sections[x.o.dyn.link]? == some x.roles.pool)=true := x.roles.linked.2.2
    rw [x.roles.linked.1,x.roles.linked.2.1,link]; rfl
  have rs : w.format.rows out x.o.dyn.file=.ok x.roles.rows := activeRows _ _ _ x.choice.profile em _ _ x.roles.active
  obtain ⟨_,e,_,stored,_,_⟩ := image p m es x.choice.profile
  rw [em] at e; cases e
  have pool : x.roles.pool.file.bytes out=m.payload := x.roles.moved ▸ stored
  unfold countedPaths
  rw [opened]
  change (do let dyn : ClassView.Section ← w.section out ".dynamic"; let strs : ClassView.Section ← w.section out ".dynstr"
             need (dyn.kind==6 && strs.kind==3 && w.sections[dyn.link]? == some strs) "inconsistent dynamic string-table link"
             let rows ← w.format.rows out dyn.file; return pathCells (strs.file.bytes out) rows raw.size)=_
  simp only [d,s,typed,need,ite_true,bind,Except.bind,rs,pool,pure,Except.pure]; rfl

theorem countedAgreement (x : Ready src raw page)
    {proof : PLift (∀ out, x.choice.plan.emit=.ok out → retainMipsRoles src out (some (action raw))=.ok ())}
    (orig : originalRoles x=.ok proof) (em : x.choice.plan.emit=.ok out) :
    ∃ cells, countedPaths out raw.size=.ok cells ∧
      countedWorlds out raw.size=.ok (roster.map fun (page,n) => (page,List.replicate n cells)) := by
  let v := x.o.v
  let p := x.choice.plan
  let m := x.o.move x.b raw
  let es := extractWords p.operations.writes.toList
  let w := projected v p es
  let r := x.roles
  let d := x.o.dyn.file
  let cells := pathCells m.payload r.rows raw.size
  unfold originalRoles at orig
  obtain ⟨⟨ws,wsOk⟩,_,orig⟩ := accepted orig
  obtain ⟨_,_,orig⟩ := accepted orig
  obtain ⟨_,_,orig⟩ := accepted orig
  obtain ⟨_,_,orig⟩ := accepted orig
  obtain ⟨⟨planned⟩,_,orig⟩ := accepted orig
  obtain ⟨⟨facts⟩,_,_⟩ := accepted orig
  have opened := fresh v p m es x.choice.profile r.geometry em
  have sel := (worlds v p m es x.choice.profile r.geometry em).trans wsOk
  rw [opened] at sel
  change phtWorlds w (fun i => w.format.field out w.format.program (w.phBase i)) .both=.ok ws at sel
  have per (world : World) (mem : world∈ws) :
      world.2.2.mapM (countedAt w out raw.size world.2.1)=.ok (List.replicate world.2.2.length cells) := by
    rw [← List.map_const']
    apply pass
    intro root inside
    obtain ⟨do_,po_,roots,_⟩ := planned world mem
    obtain ⟨rs,bs⟩ := mappedRole v p m es x.choice.profile r.geometry em d r.rows r.active r.mapped
      world.2.1 root (roots root inside) facts.2.2.1 do_ po_
    change w.mappedDynamic out world.2.1 root=.ok (_,r.rows) at rs
    change w.mappedPool out world.2.1 r.rows=.ok (_,m.payload) at bs
    unfold countedAt
    simp only [rs,bs,bind,Except.bind,pure,Except.pure]; rfl
  refine ⟨cells,seenCells x em,?_⟩
  unfold countedWorlds
  rw [opened]
  change (do let ws : List World ← phtWorlds w (fun i => w.format.field out w.format.program (w.phBase i)) .both
             ws.mapM fun (z : World) => do return (z.1,← z.2.2.mapM (countedAt w out raw.size z.2.1)))=_
  rw [sel]
  change ws.mapM _=_
  rw [←facts.2.1]
  simp only [worldShape,List.map_map]
  apply pass
  intro world mem
  cases world with | mk pg rest => cases rest with | mk ls roots =>
    simp only [per (pg,ls,roots) mem,bind,Except.bind,pure,Except.pure]; rfl

theorem mappedAfterVerified {result : {out // FileMeaning src raw page out}}
    (ok : verifiedFile src raw page=.ok result) : ∃ n, 0<n ∧
      countedWorlds result.val raw.size=.ok (roster.map fun (size,k) =>
        (size,List.replicate k (Array.replicate n (raw.push 0)))) := by
  obtain ⟨n,pos,stored⟩ := result.property.2.2.1
  unfold verifiedFile at ok
  obtain ⟨x,_,ok⟩ := accepted ok
  obtain ⟨⟨role,original⟩,_,ok⟩ := accepted ok
  obtain ⟨⟨q,joined⟩,_,ok⟩ := accepted ok
  cases ok
  have same : q.toReady=x := by
    unfold qualifyOthers at joined
    obtain ⟨_,_,joined⟩ := accepted joined
    obtain ⟨_,_,joined⟩ := accepted joined
    obtain ⟨_,_,joined⟩ := accepted joined
    cases joined; rfl
  have em : x.choice.plan.emit=.ok (realize q).val := by
    rw [←same]
    unfold realize
    split
    · rename_i e refused
      obtain ⟨_,success,_⟩ := image q.choice.plan _ _ q.choice.profile
      rw [refused] at success; cases success
    · assumption
  obtain ⟨cells,read,worlds⟩ := countedAgreement x original em
  change countedPaths (realize q).val raw.size=_ at stored
  rw [read] at stored
  cases stored
  exact ⟨n,pos,worlds⟩
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.mappedAfterVerified
