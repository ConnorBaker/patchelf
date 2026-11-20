import CellPools
import PlacedCommand
open Patchelf.Elf ClassView FixedOrigin.Normal
open FixedOrigin.GrowingNames.Transport
namespace FixedOrigin
def mainCases (files : List String) : IO Unit := do
  let text := ("/lib/" ++ String.ofList (List.replicate 200 'z')).toUTF8
  for file in files do
    let src ← IO.FS.readBinFile file
    let checks : Except String (Nat × Nat × Nat) := do
      let p ← Normal.core src text
      let x ← GrowingNames.SymbolTrace.original src p.start.s p.start.role.capture
      let q := p.a.q
      let y ← GrowingNames.SymbolTrace.originEncoded p.view
      let z ← GrowingNames.SymbolTrace.originPlanned p.view src p.a.r q.ordered q.oldFit q.clear
      let g ← sourceNames p.a.file.resources
      let ⟨_,win⟩ ← Version.selectedWindow p.a.file.resources p.a.table
      let raw := Version.PoolOrigin.raw p.view win
      let dst := Version.PoolOrigin.restored p.view src p.a.r q.ordered q.oldFit q.clear win
      let ⟨rp⟩ ← raw.roles y.acquired.seen
      let ⟨fp⟩ ← dst.roles z.acquired.seen
      let _ ← GrowingNames.SymbolTrace.Licensed.compare g.kept raw x y.acquired.obs y.origins rp
      let _ ← GrowingNames.SymbolTrace.Licensed.compare g.kept dst x z.acquired.obs z.origins fp
      let wrong : Version.PoolOrigin (encodeBody p.a.table.placed) (StringTable.mk ByteArray.empty) :=
        ⟨⟨raw.span.pos,0⟩,by change raw.span.pos+0 ≤ _; have := raw.fits; omega,by simp [Span.bytes]⟩
      let reject := GrowingNames.SymbolTrace.Licensed.allLinked wrong y.acquired.obs.v
        y.acquired.obs.data y.origins.1
      let .error "independent DYNSYM sh_link" := reject | throw "wrong DYNSYM bounds were admitted"
      return (z.acquired.value.symbols.size,z.acquired.value.worlds.length,raw.span.pos)
    IO.println s!"{file}: {repr checks}"
end FixedOrigin
def main := FixedOrigin.mainCases
