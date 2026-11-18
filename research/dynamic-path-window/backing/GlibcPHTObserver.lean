import SharedDocument

namespace ElfDenotation.GlibcPHTObserver
open Growth.FormatSpec NameOnly.RuntimeCore

/-- Page rounding for positive power-of-two pages; the public observer checks this profile. -/
def down (page x : Nat) : Nat := x / page * page
def up (page x : Nat) : Nat := (x + page - 1) / page * page

def mapStart (page : Nat) (p : Program) := down page p.address.val
def mapEnd (page : Nat) (p : Program) := up page (p.address.val + p.fileSize.val)
def mapOff (page : Nat) (p : Program) := down page p.offset.val

/-- glibc dl-load.h91–94: cover the ENTIRE PHT through rounded file-backed mapping. -/
def covers (page phoff phnum : Nat) (p : Program) : Bool :=
  p.kind.val == 1 && decide (mapOff page p ≤ phoff ∧
    phoff + phnum * 56 ≤ mapEnd page p - mapStart page p + mapOff page p)

def linkAddress (page phoff : Nat) (p : Program) : Nat :=
  mapStart page p + phoff - mapOff page p

/-- Ordered LOAD postprocessing with glibc's zero sentinel: a covering zero
link address does NOT stop the search. Zero at the end denotes malloc fallback,
whose heap address is outside this source observer. No PT_PHDR is handled here. -/
def scan (page phoff phnum : Nat) : List Program → Nat
  | [] => 0
  | p :: ps => if covers page phoff phnum p then
      let address := linkAddress page phoff p
      if address = 0 then scan page phoff phnum ps else address
    else scan page phoff phnum ps

@[simp] theorem skip_noncover (h : covers page phoff phnum p = false) :
    scan page phoff phnum (p :: ps) = scan page phoff phnum ps := by
  simp [scan, h]

@[simp] theorem skip_zero (h : linkAddress page phoff p = 0) :
    scan page phoff phnum (p :: ps) = scan page phoff phnum ps := by
  simp [scan, h]

theorem first_nonzero (cover : covers page phoff phnum p = true)
    (nonzero : linkAddress page phoff p ≠ 0) :
    scan page phoff phnum (p :: ps) = linkAddress page phoff p := by
  simp [scan, cover, nonzero]

/-- Source profile making the Nat arithmetic faithful to bounded ELF64/glibc
arithmetic. These are declared sufficient restrictions, not universal ELF validity. -/
def loadFits (page phoff : Nat) (p : Program) : Bool :=
  p.kind.val != 1 || decide (
    p.address.val % page = p.offset.val % page ∧
    p.address.val + p.fileSize.val + page - 1 < 2^64 ∧
    mapStart page p ≤ mapEnd page p ∧
    mapEnd page p - mapStart page p + mapOff page p < 2^64 ∧
    mapStart page p + phoff < 2^64)

/-- Bounded non-main AArch64 ELF64 ET_DYN, no PT_PHDR. The returned address
includes page-aligned load bias. The image/program list must come from the
actual interpretation; this function does not assert successful OS loading. -/
def observe (page bias : Nat) (header : HeaderValues .elf64)
    (programs : List Program) : Except String Nat := do
  if !(0 < page && 2 ^ Nat.log2 page == page && bias % page == 0) then
    throw "PHT observer requires positive power-of-two page and aligned bias"
  if !(header.kind.val == 3 && header.machine.val == 183 && header.phentsize.val == 56 &&
      header.phnum.val == programs.length && !(programs.any fun p => p.kind.val == 6)) then
    throw "PHT observer requires AArch64 ET_DYN/noPHDR and actual ELF64 PHT cardinality"
  if !(decide (header.phoff.val + header.phnum.val * 56 < 2^64) &&
      programs.all (loadFits page header.phoff.val)) then
    throw "PHT observer source arithmetic profile"
  let address := scan page header.phoff.val header.phnum.val programs
  if !(address != 0 && address % 8 == 0 && decide (bias + address < 2^64)) then
    throw "PHT observer requires nonzero aligned link address and bounded runtime address"
  return bias + address

def image (page bias : Nat) (value : SharedDocument.Image) : Except String Nat :=
  observe page bias value.header value.programs

end ElfDenotation.GlibcPHTObserver
