import Editor.Dynamic

namespace FirstRunpath
open Editor Header Dynamic

private def only (xs : List α) : Except String α :=
  match xs with | [x] => pure x | _ => throw "missing or ambiguous ELF role"

def assignment (strSize arrayVA arrayLen poolVA poolSize verVA tag : Nat) : Option WordRow :=
  match tag with
  | 13 => some (29,strSize) | 26 => some (26,arrayVA-8) | 28 => some (28,arrayLen+8)
  | 5 => some (5,poolVA) | 10 => some (10,poolSize) | 0x6ffffffc => some (tag,verVA) | _ => none

/-- Put the legacy last callback immediately before the original reverse-order array.
    All original callback cells and DYNAMIC rows retain their virtual addresses. -/
def realize (src path : ByteArray) : Except String ByteArray := do
  let f := format src
  unless editFormat src && (← f.read src 16 2) == 2 && (← f.read src 18 2) == 183 &&
    !path.isEmpty && !path.data.contains 0 && !cacheMarker src do throw "outside fixed AArch64 RUNPATH profile"
  let (_,ps) ← Section.rows src true
  let (_,ss) ← Section.rows src false
  let scope ← Section.inSections src ss
  let getSection := fun (s : String) => scope.lookup s.toUTF8
  let dyn ← getSection ".dynamic"
  let str ← getSection ".dynstr"
  let ver ← getSection ".gnu.version_d"
  let arr ← getSection ".fini_array"
  let pd ← only (ps.toList.filter (·.kind == 2))
  let l ← only (ps.toList.filter fun p => p.kind == 1 && p.file.covers dyn.file)
  let relro ← only (ps.toList.filter (·.kind == 0x6474e552))
  let rows ← wordsIn f (dyn.file.bytes src)
  let value := fun t => only (rows.filterMap fun (tag,v) => if tag == t then some v else none)
  unless dyn.kind == 6 && pd.file == dyn.file && pd.va == dyn.va && pd.extent == pd.file.len &&
    l.info == 6 && pd.info == 6 && l.va+dyn.file.pos == dyn.va+l.file.pos && l.file.stop ≤ src.size &&
    relro.file == l.file && relro.va == l.va && relro.extent == l.extent && arr.kind == 15 &&
    arr.va == l.va && arr.file.pos == l.file.pos && arr.file.len%8 == 0 && l.file.covers arr.file &&
    (← value 26) == arr.va && (← value 28) == arr.file.len && (← value 5) == str.va &&
    (← value 10) == str.file.len && (← value 0x6ffffffc) == ver.va && ver.kind == 0x6ffffffd &&
    rows.length*16 == dyn.file.len && !rows.any (fun r => r.1 == 15 || r.1 == 29) do throw "unsupported table geometry"
  let fini ← value 13
  let defs := ver.file.bytes src
  let pool := str.file.bytes src ++ path.push 0
  let gap := (defs.size+pool.size+15)/8*8
  let worlds := pageSizes.filter (compatible ps)
  let align := max 65536 l.alignment
  let page := l.file.pos/align*align
  let start := l.file.pos-gap
  let va := l.va-gap
  let next := (src.size+align-1)/align*align
  let delta := next-page
  unless start ≥ page && gap ≤ l.file.pos && gap ≤ l.va && worlds.contains 4096 &&
    worlds.all (fun q => va/q == l.va/q && start/q == l.file.pos/q) &&
    ps.all (fun p => p.kind != 1 || p.base == l.base || !(Area.mk p.va p.extent).overlaps ⟨va,gap⟩) do
    throw "no same-page space before the finalization array"
  let some support := memorySupport src ps ss (some dyn) none (some worlds) | throw "unresolved data readers"
  unless support.ranges.all (fun a => !(a.overlaps ⟨va,gap⟩)) do throw "registered reader in prefix"
  unless [dyn,str,ver,arr].all (fun s => s.file.stop ≤ src.size && worlds.all fun q =>
    filePagesWith ps q (fun flags => flags &&& 4 != 0) s.file.pos s.va s.file.len) do throw "source mapping disagrees"
  for s in ss.filter (fun s => s.kind == 2 || s.kind == 11) do
    unless (← f.read src (s.base+56) 8) == 24 && s.file.len%24 == 0 do throw "unsupported symbol stride"
    for i in [:s.file.len/24] do
      let base := s.file.pos+i*24
      if let some sec := ss[(← f.read src (base+6) 2)]? then
        unless sec.base != str.base && sec.base != ver.base &&
          (sec.base != arr.base || (← f.read src (base+4) 1)%16 != 3) do throw "symbol anchored to moved metadata"
  let pos := start+delta
  let put := f.putWord
  let phys ← f.read src (l.base+24) 8
  unless gap ≤ phys do throw "unrepresentable load base"
  let mut ws : Writes := [(pos,defs ++ pool), put (delta+l.file.pos-8) 0 fini,
    put l.base 8 pos,put l.base 16 va,put l.base 24 (phys-gap),put l.base 32 (l.file.len+gap),
    put l.base 40 (l.extent+gap),put relro.base 8 (delta+relro.file.pos),put pd.base 8 (delta+pd.file.pos)]
  for ((tag,_),i) in rows.zipIdx do
    let pair := assignment str.file.len arr.va arr.file.len (va+defs.size) pool.size va tag
    if let some r := pair then
      let raw := prefixBytes f [r] .empty
      unless preserves src (fileReaders ps support.ranges) [(dyn.file.pos+i*16,raw)] &&
        support.destinations.all (fun a => !(a.overlaps ⟨dyn.va+i*16,16⟩)) do throw "observed dynamic operand"
      ws := (delta+dyn.file.pos+i*16,raw)::ws
  for s in ss do
    let moved := if s.base == arr.base then some (arr.va-8,delta+arr.file.pos-8,arr.file.len+8)
      else if s.base == str.base then some (va+defs.size,pos+defs.size,pool.size)
      else if s.base == ver.base then some (va,pos,defs.size) else none
    if let some (a,o,n) := moved then
      let alignment := if s.base == arr.base && s.alignment != 0 then s.alignment.gcd a else s.alignment
      unless s.alignment &&& (s.alignment-1) == 0 && s.va%(max 1 s.alignment) == 0 &&
        a%(max 1 alignment) == 0 && (s.base != arr.base || a%f.width == 0) do throw "unaligned section"
      ws := ws ++ [put s.base (f.rowAddress false) a,put s.base (f.rowOffset false) o,
        put s.base (f.rowSize false) n,put s.base (f.rowAlignment false) alignment]
    else if s.va ≥ l.va && s.va < l.va+l.extent then ws := put s.base 24 (s.file.pos+delta) :: ws
  let out := emit (src ++ ⟨Array.replicate (next-src.size) 0⟩ ++ src.extract page l.file.stop) ws
  let old ← observe src
  let fresh ← observe out
  unless fresh.filter (·.1 != .dynamic 29) == old && fresh.filter (·.1 == .dynamic 29) == [(.dynamic 29,path)] &&
    (← printPath? out) == some path do throw "published path or retained names differ"
  return out
end FirstRunpath
