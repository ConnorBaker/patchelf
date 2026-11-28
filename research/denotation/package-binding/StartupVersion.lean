import ElfInput
import Editor.Window
import Editor.DynamicStartup

namespace PackageBinding.StartupVersion
open Editor Header ElfInput
private abbrev E := Except String
private def ensure (ok : Bool) (why : String) : E Unit := unless ok do throw why

/-- Virtual memory immediately following ordinary glibc AArch64 non-PLT RELA.
    Resolver hook and PLT stores carry environment-dependent values. -/
structure Phase (src : ByteArray) where
  memory : View
  otherWrites : List Area

def Phase.word (p : Phase src) (f : Format) (base ordinal : Nat) : E Nat := do
  let site := Area.mk (base+2*ordinal) 2
  ensure (p.otherWrites.all (!site.overlaps ·)) "version shares a PLT or resolver store"
  f.read (p.memory.area site) 0 2

/-- File-backed GNU ELF64 DSO, 4 KiB pages, no audit, IFUNC or unmodeled startup table.
    The load bias is an explicit property of the process. -/
def phase (src : ByteArray) (bias : BitVec 64) : E (Phase src) := withStrings src fun f ps _ one _ => do
  ensure ((← f.read src 16 2) == 3) "requires a shared object"
  let some dyn := ps.find? (·.kind == 2) | throw "missing PT_DYNAMIC"
  let rows ← Dynamic.wordsIn f (dyn.file.bytes src)
  let supported := [0,1,2,3,4,5,6,7,8,9,10,11,14,15,20,23,29,0x6ffffef5,0x6ffffff0,0x6ffffffe,0x6fffffff]
  ensure (rows.all fun (k,_) => supported.contains k) "unmodeled startup tag"
  let mapped : View := ⟨f.limit,fun i j => ((region ps i (j-i)).toOption.map (·.bytes src)).getD .empty⟩
  let mut mem := mapped
  let add := fun a => f.encode (bias + BitVec.ofNat 64 a).toNat 8
  let dynamic := Area.mk dyn.va dyn.file.len
  for (effect,i) in (DynamicStartup.values rows (dyn.info &&& 2 != 0) 183).toList.zipIdx do
    if let .biased raw := effect then mem := mem.write (dyn.va+16*i+8,add raw)
  let plt := Area.mk (← one 23) (← one 2)
  let syms := Area.mk (← one 6) 24
  ensure ((← one 20) == 7 && (← one 11) == 24 && plt.len % 24 == 0) "unsupported table stride"
  let rel ← if rows.any (·.1 == 7) then do
      ensure ((← one 9) == 24) "noncanonical RELA stride"
      pure (Area.mk (← one 7) (← one 8))
    else pure (Area.mk 0 0)
  ensure (!rel.overlaps plt && (rel.len == 0 || rel.pos != 0) && rel.stop ≤ f.limit && plt.stop ≤ f.limit) "overlapping or invalid loader tables"
  let inputs := [dynamic,plt,rel,syms]
  let mut otherWrites : List Area := [⟨(← one 3)+8,16⟩]
  for i in [:plt.len/24] do
    let record := mem.read (plt.pos+24*i) (plt.pos+24*(i+1))
    ensure ((← f.read record 8 8) % 2^32 == 1026) "unsupported PLT write"
    otherWrites := ⟨← f.read record 0 8,8⟩ :: otherWrites
  ensure (otherWrites.all fun a => inputs.all (!a.overlaps ·)) "resolver or PLT can alter a source table"
  ensure (rel.len % 24 == 0) "partial RELA record"
  for i in [:rel.len/24] do
    let record := mem.read (rel.pos+24*i) (rel.pos+24*(i+1))
    let info ← f.read record 8 8
    if info == 0 then continue
    ensure (info == 1027 || (info == 257 && mem.area syms == ⟨Array.replicate 24 0⟩)) "unmodeled symbol or relocation"
    let dest := Area.mk (← f.read record 0 8) 8
    let bytes ← region ps dest.pos 8
    ensure (filePagesWith ps 4096 (fun flags => flags &&& 2 != 0) bytes.pos dest.pos 8 &&
      !dest.overlaps dynamic && !dest.overlaps plt) "unsupported write or changing loader roots"
    mem := mem.write (dest.pos,add (← f.read record 16 8))
  return ⟨mem,otherWrites⟩

/-- Existing package join with requester halfwords read at the binding phase. Symbol,
    spelling and startup version-roster inputs retain their own acquisition assumptions. -/
def Phase.imports (p : Phase src) (sites : List Nat) :=
  readSlotsWith src sites (fun f _ => p.word f)

end PackageBinding.StartupVersion
