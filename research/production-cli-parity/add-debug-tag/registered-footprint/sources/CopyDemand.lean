import EffectFootprint
namespace Patchelf.Elf.ClassView.DebugTag

/-- File-relative provider spans for the direct GNU i386 COPY operation.
    The consumer width is unknown, so retain every possible copied byte.
    The elected prefix can include unreachable symbols, a conservative bound. -/
def copyDemands (f : Format) (syms : ByteArray) : Except String (List Span) := do
  let mut spans := []
  for i in [:syms.size/f.symbol.size] do
    let field := f.field syms f.symbol (i*f.symbol.size)
    let info := field .info
    let kind := info%16
    let binding := info/16
    let visibility := field .flags%4
    let n := field .fileSize
    let addr := field .value
    let index := field .link
    if n == 0 || ![1,2,10].contains binding || visibility == 1 || visibility == 2 ||
        ![0,1,2,5,6,10].contains kind || (addr == 0 && index != 0xfff1 && kind != 6) then continue
    need (kind != 10 && index < 0xff00 && addr+n ≤ 2^32)
      "COPY requires a bound for the resolved provider address"
    spans := ⟨addr,n⟩ :: spans
  return spans

end Patchelf.Elf.ClassView.DebugTag
