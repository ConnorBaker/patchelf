import ImportAcquisition
open Patchelf Elf CLI ClassView I386Image PoolAppend
namespace ImportPlacement

def original (src : ByteArray) : Except String (Context src) := do
  let ⟨v,pv⟩ ← getRead (view src)
  let ⟨ls,hl⟩ ← (match h : v.i386Pages src with
    | some xs => pure (⟨xs,h⟩ : {ls // v.i386Pages src=some ls})
    | none => throw "missing i386 pages")
  let ⟨os,ho⟩ ← getRead (v.i386ProgramRoles src ls)
  let o := os.headD 0
  let ⟨pair⟩ ← demand (os=[o,o]) "distinct original PHT roles"
  let es := v.dynamicExtents src o
  let e := es[0]?.getD ⟨0,0⟩
  let ⟨area⟩ ← demand (es=#[e]) "ambiguous original DYNAMIC"
  let ⟨rows,ha⟩ ← getRead (v.activeRuntimeRows src e.pos e.len (some ls))
  let ⟨(va,pool),hp⟩ ← getRead (v.mappedPool src ls rows)
  return ⟨src.size,rfl,v,⟨e,o,ls,rows,pool,#[],#[],#[]⟩,pv,hl,ho.trans (congrArg Except.ok pair),area,
      ha,va,hp,fun a n => getRead (v.runtimeBytes (some ls) src a n)⟩

def predicted (p : Model) (rows : Tags) (frame : p.Frame) (g : Geometry p) (active : p.v.activeRuntimeRows p.out g.ext.pos g.ext.len (some g.pages)=.ok rows) : Except String (Context p.out) := do
  let coord := fun n => dynamicValue rows n "runtime string-table coordinate" "missing tag"
  let ⟨addr,ha⟩ ← getRead (coord 5)
  let ⟨size,hn⟩ ← getRead (coord 10)
  let ⟨o,back,_⟩ ← p.origin frame g addr size
  let ⟨ok⟩ ← demand (o=p.move.file.pos ∧ size=p.move.payload.size) "mapped pool is not the planned payload"
  have read : p.v.runtimeBytes (some g.pages) p.out addr size=.ok p.move.payload := by
    unfold View.runtimeBytes
    rw [back]
    exact congrArg Except.ok (by simpa only [ok.1,ok.2] using p.payload frame)
  have pool : p.v.mappedPool p.out g.pages rows=.ok (addr,p.move.payload) := by
    dsimp only [coord] at ha hn
    simp [View.mappedPool,ha,hn,read,bind,Except.bind,pure,Except.pure]
  return ⟨p.size,placed_size _ _ frame.install,p.v,⟨g.ext,g.origin,g.pages,rows,p.move.payload,#[],#[],#[]⟩,
    g.parsed,g.mapped,g.selected,g.declared,active,addr,pool,p.mappedBytes frame g⟩
end ImportPlacement
