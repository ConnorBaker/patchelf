import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

def main (args : List String) : IO Unit := do
  let [src] := args | throw <| IO.userError "usage: ObservePublication.lean INPUT"
  let bytes ← IO.FS.readBinFile src
  let pe ← IO.ofExcept <| (parse bytes).mapError reprStr
  let e := pe.elf
  let h := e.header
  let parts := FileTrailer.split bytes e
  let some rows := e.dynamic | throw <| IO.userError "missing DYNAMIC"
  let some p := e.phdrs.find? (·.type == Layout.PhType.PT_DYNAMIC) | throw <| IO.userError "missing PT_DYNAMIC"
  let some i := e.dynamicIdx | throw <| IO.userError "missing SHT_DYNAMIC"
  let some sh := (Decode.decodeShdrs bytes h.shoff.val h.shnum.toNat)[i]? | throw <| IO.userError "missing shdr"
  let [(path,n)] := rows.toList.zipIdx.filter (·.1.isRpathish) | throw <| IO.userError "expected one path"
  let pos := p.offset.val+n*16
  let apart := fun a l => decide (a+l≤pos ∨ pos+16≤a)
  let reads := pathProgramReads parts.body e
  let some pool := e.dynstrIdx.bind (e.sections[·]?) | throw <| IO.userError "missing named pool"
  let separate := e.phdrs.all fun seg => !hasProgramPayload seg ||
    decide (seg.offset.val+seg.filesz.val ≤ pool.offset.val ∨ pool.offset.val+pool.encodedSize ≤ seg.offset.val)
  let cacheAbsent := (e.findIdxByName ResolutionCache.sectionName.toUTF8).isNone
  let pathText ← flagDynStrings e path.tag
  IO.println s!"source parse ok; body equals input {parts.body == bytes}; cache absent {cacheAbsent}; path {pathText.map String.fromUTF8?}"
  IO.println s!"slot {pos}+16; prefix {n}; total {rows.size}; SHT offset/capacity {sh.offset.val}/{sh.size.val/16}; PT {p.offset.val}/{p.filesz.val/16}"
  IO.println s!"disjoint EH/PHT/SHT {apart 0 64}/{apart h.phoff.val (h.phnum.toNat*56)}/{apart h.shoff.val (h.shnum.toNat*64)}; named pool separation {separate}; elected program reads {reads.size}; source PT/SHT agreement {decide e.ptDynamicAgreement}; LOAD congruence {decide e.segmentCongruence}"
  let .bytes out ← IO.ofExcept <| (compactDynamicRows parts.body e (pure ·.isRpathish)).mapError CliError.message
    | throw <| IO.userError "no changed compaction"
  let target ← IO.ofExcept <| (parse out).mapError reprStr
  let initial : FlagFileState := ⟨ProgramEditSource.ofInput parts.body pe,none⟩
  let (_, stepped) ← (flagStep (.ok (.bytes out)) .path).run initial
  let (_, full) ← (flagRunActions { flags := ["--remove-rpath"] } {}).run initial
  let published ← IO.ofExcept <| FileTrailer.restore bytes e parts full.bytes
  let ok := (validateBytes published).mapError ValidateFailure.message
  IO.println s!"compacted parse ok; resulting LOAD congruence {decide target.elf.segmentCongruence}; flagStep unchanged from compaction {stepped.bytes == out}; full flag bytes agree {full.bytes == stepped.bytes}; trailer restoration identity {published == out}"
  match ok with
  | .ok () => IO.println "final validation ok"
  | .error err => IO.println s!"final validation refused {err}"

#print axioms main
