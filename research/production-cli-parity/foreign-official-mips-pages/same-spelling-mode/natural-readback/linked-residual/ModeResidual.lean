import LinkedSupport
open Patchelf Elf ClassView StoredNeeded
namespace ModeVersions

def namedResidual (v : View) (bs : ByteArray) := do
  mipsPathResidual v bs (← v.section bs ".dynamic") (← v.section bs ".dynstr")

def residual (s : ModeWitness.Source src text tag) :
    Except String {z // namedResidual s.v src=.ok z ∧ namedResidual s.v (emit src s.ws)=.ok z} := do
  let ⟨names,hn⟩ ← readOriginal ((s.v.sections[s.v.names]?).elim (.error "missing section names") Except.ok)
  have namesAt : s.v.sections[s.v.names]?=some names := by cases h : s.v.sections[s.v.names]? <;> simp_all
  let ⟨strings⟩ ← keep src s.ws names.file
  have named (n : String) : s.v.section (emit src s.ws) n=s.v.section src n := by
    simp only [View.section,namesAt,strings]
  let ⟨dyn,hd⟩ ← readOriginal (s.v.section src ".dynamic")
  let ⟨pool,hp⟩ ← readOriginal (s.v.section src ".dynstr")
  let ⟨bytes⟩ ← keep src s.ws pool.file
  let f := s.v.format
  let ⟨active,hr⟩ ← readOriginal (f.rows src dyn.file)
  let some i := s.roles.findFinIdx? (fun r => r.table == dyn.file && r.rows.size == active.size)
    | throw "named active table was not elected"
  let r := s.roles[i]
  let ⟨atTable⟩ ← needProof (r.table=dyn.file ∧ r.rows.size=active.size) "different active extent"
  let target := r.rows.map (ModeSource.tagOnly tag)
  have fresh : f.rows (emit src s.ws) dyn.file=.ok target := atTable.1 ▸ s.rows i
  have size : target.size=active.size := Array.size_map.trans atTable.2
  let positions := (Array.range (dyn.file.len/f.dynamic.size)).drop (active.size+1)
  let row := fun bs i => f.field bs f.dynamic (dyn.file.pos+i*f.dynamic.size)
  let cells := fun bs i => (row bs i .tag,row bs i .value)
  let ⟨lic⟩ ← needProof (Licensed src s.ws []) "conflicting source writes"
  let ⟨rights⟩ ← allReads (P:=fun i => cells (emit src s.ws) i=cells src i) positions.toList fun j _ => do
    let field := ModeSource.cell f src s.ws [] lic (dyn.file.pos+j*f.dynamic.size)
    let some t := field .tag (row src j .tag) | throw "changed residual tag"
    let some v := field .value (row src j .value) | throw "changed residual value"
    return ⟨Prod.ext t.down v.down⟩
  have tail : positions.map (cells (emit src s.ws))=positions.map (cells src) :=
    Array.map_congr_left fun j hj => rights j hj.val
  let ⟨refs,seen⟩ ← readOriginal (refStrings (pool.file.bytes src) (positions.map (cells src)))
  return ⟨(positions.map (cells src),refs),by
    dsimp only [f] at hr
    simp only [namedResidual,hd,hp,Except.bind,Bind.bind,mipsPathResidual,hr]
    change (do return (positions.map (cells src),← refStrings (pool.file.bytes src) (positions.map (cells src)))) = _
    rw [seen]; rfl,by
    dsimp only [f] at fresh
    simp only [namedResidual,named,hd,hp,Except.bind,Bind.bind,mipsPathResidual,fresh,size,bytes]
    change (do return (positions.map (cells (emit src s.ws)),← refStrings (pool.file.bytes src) (positions.map (cells (emit src s.ws))))) = _
    rw [tail,seen]; rfl⟩

end ModeVersions
