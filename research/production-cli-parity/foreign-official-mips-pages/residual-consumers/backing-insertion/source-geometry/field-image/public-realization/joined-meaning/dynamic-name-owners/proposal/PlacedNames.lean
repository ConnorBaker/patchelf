import NineRows
open Patchelf Elf ClassView Fields Fields.Columns

namespace Fields.Columns
/-- Both reads are re-elected from the emitted bytes with this role's page size and
    PHT origin. The cell rights refer to the original and the planned copied pool. -/
theorem mappedNine (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out)
    (d : Span) (rows oldRows : Array Row) (hr : RowProfile p m es d rows)
    {dy pi di : Fin (projected v p es).segments.size} (hd : Direct v p m es d rows dy pi di)
    (layers : List LoadPages) (root : Nat) (canonical : root=(projected v p es).pht.pos)
    (decl : Patchelf.Research.MipsGrowth.plannedExtents v p es=#[⟨progs v p es dy .address,d.len⟩])
    (dynamicOrigin : pageOrigin layers ⟨progs v p es dy .address,d.len⟩=some d.pos)
    (poolOrigin : pageOrigin layers ⟨m.addr,m.file.len⟩=some m.file.pos)
    (old copied raw : ByteArray) (mode : Nat) (tag : mode=15 ∨ mode=29)
    (payload : m.payload=copied++raw.push 0)
    (schedule : rows=oldRows.map (pathRow copied.size mode m.addr m.file.len))
    (before : pathRoleStrings old oldRows=.ok refs)
    (kept : ∀ r∈oldRows, ∀ n, pathTag r.1=false → pathStringTag r.1=true →
      (StringTable.mk old).lookup r.2=some n → (StringTable.mk copied).lookup r.2=some n) :
    (do let (_,rs) ← (projected v p es).mappedDynamic out layers root
        let (_,pool) ← (projected v p es).mappedPool out layers rs
        pathRoleStrings pool rs) =
    .ok (refs.map (requestName mode ((StringTable.findNullFrom raw 0 0).getD raw))) := by
  obtain ⟨dynamic,pool⟩ := mappedRole v p m es hp g em d rows hr hd layers root canonical decl dynamicOrigin poolOrigin
  simp only [dynamic,pool,bind,Except.bind]
  rw [payload,schedule]
  exact nineRows old copied raw oldRows mode m.addr m.file.len tag before kept
end Fields.Columns
#print axioms Fields.Columns.mappedNine
