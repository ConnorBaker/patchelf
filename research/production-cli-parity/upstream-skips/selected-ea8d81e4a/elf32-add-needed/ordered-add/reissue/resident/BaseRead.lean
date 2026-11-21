import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView I386Image OrderedAdd
namespace Reissue
/-- The package's compiled reader is rooted at the RELRO base. Elect its
    first terminator so the certificate promises a read at the old bound. -/
def base (src : ByteArray) : Except String (Span × StringRefs) := do
  let v ← view src
  let some ls := v.i386Pages src | throw "missing original mapping"
  let [r] := (progRows v (fun i => v.format.field src v.format.program (v.phBase i))).filter
    (fun r => r .kind == 0x6474e552) | throw "ambiguous original RELRO"
  let rows ← v.activeRuntimeRows src (r .address) (r .fileSize) (some ls)
  let q := Span.mk (r .address) ((rows.size+1)*v.format.dynamic.size)
  return (q,← fixedRefs v src ls q (·==1))

def readAt (out : ByteArray) (q : Span) : Except String StringRefs := do
  let v ← view out
  let some ls := v.i386Pages out | throw "missing fixed mapping"
  fixedRefs v out ls q (·==1)

abbrev CompiledRead (src out : ByteArray) (names : List ByteArray) := ∃ q ns, base src = .ok (q,ns) ∧
  readAt out q = .ok (prependNeededStrings names ns)

/-- The new rows and spelling come from source assignments and the planned
    pool. No read of emitted file bytes occurs in this acquisition. -/
def atPlan (p : Plan src name policy more) : Except String (PLift (CompiledRead src p.image.out (name::more))) := do
  let ⟨(q,ns),old⟩ ← getRead (base src)
  let m := p.image
  let stride := m.format.dynamic.size
  let ⟨pos,_,_⟩ ← m.origin p.frame p.world q.pos q.len
  let mut rs := #[]
  for j in [:q.len/stride] do
    let r := m.row m.format.dynamic (pos+j*stride)
    if r .tag==0 then break
    rs := rs.push (r .tag,r .value)
  let ⟨rows⟩ ← m.active p.frame p.world rs q
  let ⟨_,pool⟩ ← m.poolForRows p.frame p.world rs
  let ⟨xs,decoded⟩ ← getRead (refStrings m.move.payload rs (·==1))
  let ⟨names⟩ ← demand (xs = prependNeededStrings (name::more) ns)
    "planned original-base dependency names differ"
  return ⟨by
    refine ⟨q,ns,old,?_⟩
    dsimp only [m] at rows pool decoded
    simp only [readAt,p.world.parsed,p.world.mapped,bind,Except.bind,fixedRefs,rows,pool,decoded,names]⟩
end Reissue
