import GuardFrame
open Patchelf Elf CLI ClassView I386Image StoredNeeded OrderedAdd
namespace DependencyGuard

structure Original (src dst : ByteArray) where
  refs : List StringRefs
  parsed : View
  parse : view dst=.ok parsed
  namesRead : parsed.stringRoles dst pathStringTag=.ok refs
  cache : ∃ rs, (noRuntimeCache dst.size).run dst=.ok ((),rs)
  reloc : retainRuntimeRelocations src dst=.ok ()
  imports : ∃ packet, i386Imports src=.ok packet ∧ i386Imports dst=.ok packet ∧ (packet==packet)=true
  objects : ∃ vs, i386PathObjects src=.ok vs ∧ i386PathObjects dst=.ok vs

def originalWords (src : ByteArray) (ws : Words) (pool : ClassView.Section) (fmt : Format) (rows : Rows) :
    Except String (Original src (emit src ws)) := do
  let ⟨license⟩ ← demand (Licensed src ws [pool.file]) "words change pool"
  let p := CompiledDependencies.stable src ws pool fmt
  have eq : p.out=emit src ws := CompiledDependencies.stable_out license
  let ⟨f⟩ ← p.enroll
  let g ← p.geometry f
  let ⟨active⟩ ← p.active f g rows
  let ⟨ns,read⟩ ← names p f g rows active
  let ⟨rel⟩ ← p.relocations f g rows active
  let ⟨c⟩ ← p.cacheReads src f
  let ⟨os,orig,obs⟩ ← I386Object.selected src p f g
  let a ← (← ImportPlacement.original src).capture
  let ⟨pkt,oldView,newView⟩ ← ImportPlacement.fromOriginal src .empty a p rows f g active
  let ⟨self⟩ ← demand ((pkt==pkt)=true) "import packet equality"
  let ans : Original src p.out := ⟨ns,p.v,g.parsed,read,c,rel,⟨pkt,oldView,newView,self⟩,⟨os,orig,obs⟩⟩
  return eq ▸ ans
end DependencyGuard
#print axioms DependencyGuard.originalWords
