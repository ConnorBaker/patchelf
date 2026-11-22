import FirstCandidate
import OriginalTable
import LayoutPayload
open Patchelf Elf ClassView MappedPathSet CLI Encoder PackageRpath.Publication
namespace LayoutOS

structure Qualified (src raw : ByteArray) (e : ElfFile) where
  table : ElfFile
  election : (StoredPolicy.sourceLayout src raw e).map (fun q => q.val.1)=.ok (encodeBody table)
  os : Outcome src (encodeBody table)

def fromOriginal (src raw : ByteArray) (e : ElfFile) : Except String (Qualified src raw e) := do
  let ⟨t,election⟩ ← StoredPolicy.originalTable src raw e
  let ⟨os⟩ ← qualify src t
  return ⟨t,election,os⟩

theorem Qualified.first {pe : ParsedElf} (q : Qualified src raw pe.elf) (s : PathNameSource)
    (dest file : String) (opts : Options)
    (input : ordinaryPathInput (forceArgs raw dest #[file]) src=pure pe)
    (cls : src[4]?=some 2) (little : src[5]?=some 1) (machine : src[18]?=some 183)
    (shape : (!raw.isEmpty && !raw.data.contains 0)=true)
    (original : pathNameSource src=.ok (some s)) (unchanged : (check src s raw opts.forceRpath src).isOk=false)
    (whole : (FileTrailer.split src pe.elf).body=src)
    (rights : ((ResolutionCache.cacheOwner src pe.elf).toOption == some none &&
      (s.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src pe.elf).isEmpty)=true)
    (single : PathOccurrences.multiple s=false)
    (skip : supported s=false ∨ bounded s=false)
    (registered : PathOccurrences.evidence src raw opts.forceRpath=.ok (.registered (some s)))
    (force : opts.forceRpath=true)
    (changed : encodeBody q.table≠src) (holes : StoredPolicy.StableHoles src (encodeBody q.table) (FileTrailer.split src pe.elf))
    (checked : check src s raw opts.forceRpath (encodeBody q.table)=.ok (encodeBody q.table))
    (valid : (validateBytes (encodeBody q.table)).isOk=true) :
    (∀ w w', IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile (forceArgs raw dest #[file]) opts ⟨file⟩ w =
        commitPrepared (forceArgs raw dest #[file]) opts ⟨file⟩ src (encodeBody q.table,some (encodeBody q.table)) w') ∧
      ∃ t, pathNameSource (encodeBody q.table)=.ok (some t) ∧ (policies t==policies s)=true :=
  StoredPolicy.firstFileOfLayout src raw (encodeBody q.table) s pe dest file opts input
    cls little machine shape original unchanged whole rights single skip registered force
    q.election changed holes checked valid q.os
end LayoutOS
