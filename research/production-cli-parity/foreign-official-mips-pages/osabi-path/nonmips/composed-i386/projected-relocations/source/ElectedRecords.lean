import PairRecords
import RelocationRoles
open Patchelf Elf ClassView DirectRelocations
namespace I386Relocations
theorem Pair.reopen (p : Pair) (v : View) (bytes : ByteArray) (ls : List LoadPages) (origin : Nat)
    (seen : view bytes=.ok v) (pages : v.i386Pages bytes=some ls)
    (pht : v.i386ProgramRoles bytes ls=.ok [origin,origin]) (ext : Span) (rows : Rows)
    (dyn : v.dynamicExtents bytes origin=#[ext]) (positive : ext.len≠0)
    (active : v.activeRuntimeRows bytes ext.pos ext.len (some ls)=.ok rows)
    (seenTables : v.observeRelocationRows bytes (some ls) rows sample=.ok p.sampled) :
    relocationViews bytes View.i386ProgramRoles sample=.ok (v.format,[p.sampled,p.sampled]) :=
  relocation_alias seen pages pht (.inr ⟨ext,rows,dyn,positive,active,seenTables⟩)
end I386Relocations
