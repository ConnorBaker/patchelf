import TypedWitness
open Patchelf.Research.ProductionInsertion Patchelf.Research.SourceStage

def main (args : List String) : IO Unit := do
  let request := "$ORIGIN/lib"
  if args.isEmpty then throw <| IO.userError "supply original ELF64 little-endian binaries"
  for file in args do
    let src ← IO.FS.readBinFile file
    let .ok a := readOrdinary src | throw <| IO.userError s!"{file}: source selection"
    let before ← IO.monoMsNow
    match typedWitness src request a 29 with
    | .error err => throw <| IO.userError s!"{file}: {err}"
    | .ok i => IO.println s!"{file} pool={i.g.pool.val} dynamic={i.g.dynamic.val} load={i.g.owner.val} position={i.p.off} payload={i.payload.size} witness_ms={(← IO.monoMsNow)-before}"
    let .error _ := typedWitness src request {a with load := a.v.segments.size} 29
      | throw <| IO.userError "out-of-range original LOAD index passed"
    -- The separate DYNAMIC row producer has to rule out conflicting tag/value slots.
    let .ok _ := typedWitness src request {a with strsz := a.strtab} 29
      | throw <| IO.userError "typed section/frame admission unexpectedly joined DYNAMIC-slot identity"
