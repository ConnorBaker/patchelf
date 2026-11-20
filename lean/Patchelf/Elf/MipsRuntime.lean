module
public import Patchelf.Elf.ClassCacheNotes

@[expose] public section
namespace Patchelf.Elf.ClassView

/-- A relative entry denotes an address in the image. The absolute alternative
    denotes its literal pointer. glibc gives a present relative tag priority. -/
def mipsDebugWord (f : Format) (base : Nat) (rows : Array (Nat × Nat)) : Option (Nat × Nat) :=
  (lastTag? (Array.range rows.size) (fun i => rows[i]!.1) 0x70000035).map (fun i =>
    (0x70000035,(base+i*f.dynamic.size+rows[i]!.2)%256^f.word)) |>.orElse fun _ =>
    lastTag? rows Prod.fst 0x70000016

/-- Require the linked string actions to describe both loader roles on this
    publication profile. Return the independently decoded debugger operands. -/
def View.mipsRoles (v : View) (bs : ByteArray) :
    Except String (List (Nat × List (Option (Nat × Nat)))) := do
  let f := v.format
  let p := fun i => f.field bs f.program (v.phBase i)
  let reference ← if v.sections.any (·.kind == 6) then v.dynamicStrings bs else pure #[]
  let writes := ((List.range v.segments.size).map p).filterMap fun row =>
    if row .kind == 1 then some (row .flags &&& 2 != 0) else none
  let worlds ← phtWorlds v p .both
  worlds.mapM fun (page,layers,origins) => do
    -- Use the same last-LOAD and file/zero-fill classification for write access.
    let writable := layers.zipWith (fun layer allowed => {layer with readable := allowed}) writes
    let roles ← origins.mapM fun origin => do
      let extents := v.dynamicExtents bs origin
      if extents.isEmpty then
        need reference.isEmpty "MIPS runtime DYNAMIC is absent"
        return none
      let (base,rows) ← v.readDynamicExtent bs (some layers) extents "expected one runtime DYNAMIC"
      let (_,pool) ← v.mappedPool bs layers rows
      need ((← refStrings pool rows) == reference) "MIPS mapped dynamic strings differ from linked strings"
      let debug := mipsDebugWord f base rows
      if let some (_,addr) := debug then
        need (addr % f.word == 0 && addr+f.word ≤ 256^f.word && (List.range f.word).all fun i =>
          match initialByte writable (addr+i) with
          | .missing => false
          | .zero => true
          | .file offset => offset < Layout.roundUp bs.size page) "MIPS mapped debugger word is not writable"
      return debug
    return (page,roles)

def retainMipsRoles (src dst : ByteArray) : Except String Unit := do
  unless src[4]? == some 1 && (src[7]? == some 0 || src[7]? == some 3) do return
  let f := Format.mk false (src[5]? == some 2)
  unless f.field src f.header 0 .machine == 8 do return
  let old ← (← view src).mipsRoles src
  let new ← (← view dst).mipsRoles dst
  need (old.all fun (page,expected) => new.lookup page == some expected)
    "MIPS loader debugger operand changed"

end Patchelf.Elf.ClassView
