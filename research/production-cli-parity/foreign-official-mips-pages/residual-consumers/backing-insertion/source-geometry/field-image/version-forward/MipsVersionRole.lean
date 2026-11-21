import MipsVersionChain
import WorldRole
open Patchelf Elf ClassView Fields Fields.Columns StoredNeeded MappedRequirements
namespace Fields.VersionGrowth

theorem readRole_after_plan (v : View) (p : PlacementImage) (m : Move) (es : List Fields.Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out)
    (d : Span) (rows : Array Row) (hr : RowProfile p m es d rows)
    {dy pi di : Fin (projected v p es).segments.size} (hd : Direct v p m es d rows dy pi di)
    (pages : List LoadPages) (root base : Nat) (canonical : root=(projected v p es).pht.pos)
    (decl : Patchelf.Research.MipsGrowth.plannedExtents v p es=#[⟨progs v p es dy .address,d.len⟩])
    (dynamicOrigin : pageOrigin pages ⟨progs v p es dy .address,d.len⟩=some d.pos)
    (poolOrigin : pageOrigin pages ⟨m.addr,m.file.len⟩=some m.file.pos)
    (needRoot : rows.filter (·.1 == 0x6ffffffe)=#[(0x6ffffffe,base)])
    (noDefs : rows.filter (·.1 == 0x6ffffffc)=#[])
    {packet : {entries : List MappedRequirements.Entry // ∀ out, p.emit=.ok out →
       readChain (projected v p es) out pages ⟨m.payload⟩ base=.ok entries}}
    (_cert : mappedPlan p m es hp (projected v p es) pages base=.ok packet)
    (names : refStrings m.payload rows=.ok refs) :
    readRole (projected v p es) out pages root =
      (do let dyn := progs v p es dy .address
          let syms ← MappedVersym.observeRows (projected v p es) out pages dyn rows m.payload
          pure ⟨root,(dyn,rows),(m.addr,m.payload),refs,packet.val,syms,[]⟩) := by
  obtain ⟨dynamic,pool⟩ := mappedRole v p m es hp g em d rows hr hd pages root canonical decl dynamicOrigin poolOrigin
  have ds : atRows (projected v p es) out pages rows m.payload=.ok packet.val := by
    unfold atRows
    rw [needRoot]
    exact packet.property out em
  have defs : MappedDefinitions.atRows (projected v p es) out pages rows m.payload=.ok [] := by
    unfold MappedDefinitions.atRows
    rw [noDefs]; rfl
  simp only [readRole,dynamic,pool,bind,Except.bind,names,ds,defs,pure,Except.pure]
end Fields.VersionGrowth
#print axioms Fields.VersionGrowth.readRole_after_plan
