import Count
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases Writer

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let old ← IO.ofExcept (view src)
    let some (n,rt) ← IO.ofExcept (cacheOwner src pe.elf) | throw (IO.userError "missing owner")
    let g ← IO.ofExcept (geometry src pe.elf n rt)
    let x ← IO.ofExcept (assignments src pe.elf n g)
    let projected ← IO.ofExcept (Projection.table src x.val)
    let actual ← IO.ofExcept (removeWithProgramMap src pe.elf)
    let body := actual.1
    let new ← IO.ofExcept (view body)
    let count := pe.elf.sections.size-1
    let countWord := (Span.mk 60 2,writeU16 count.toUInt16)
    let base := Span.mk 40 8
    let offPatch := fun (pos : Nat) => (base,writeU64 pos.toUInt64)
    let shell := body ++ new.sht.bytes body
    let shifted := [offPatch body.size]
    let moved ← IO.ofExcept (view (emit shell shifted))
    let equal := (base,base.bytes src)::x.val
    IO.println s!"{file}: source/surviving rows={old.sections.size}/{new.sections.size}, elected table={new.sht.pos}+{new.sht.len}, geometry base={g.sh}, projected ELF64 LE={projected.format == le64}, original offset held={decide (Licensed src x.val [base])}, countword={x.val.any (· == countWord)}, actual=emit:{actual.1 == emit src x.val}"
    IO.println s!"equal offset write held={decide (Licensed src equal [base])}, emitted identical={emit src equal == body}; duplicate table selected={moved.sht.pos == body.size}, row records same={moved.sections == new.sections}, altered offset held={decide (Licensed shell shifted [base])}, stride32 rejected={!(view (emit body [(⟨58,2⟩,writeU16 32)])).isOk}"
