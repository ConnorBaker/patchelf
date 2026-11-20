import LiteralGrowth
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet
namespace FixedOrigin.Normal

structure Start {src text : ByteArray} (pe : ParsedElf) where
  s : PathNameSource
  file : File src pe
  role : SourceRole src text s false
  cache : ResolutionCache.cacheOwner src pe.elf = .ok none
  runtimeCache : s.view.runtimeCacheNotes src = .ok []
  readers : (pathProgramReads src pe.elf).isEmpty = true
  readable : s.worlds.any (fun (_,rs) => rs.any fun r => r.strings.any fun (tag,x) => pathTag tag && x.isNone) = false

theorem Start.elected {src text : ByteArray} {pe} (a : Start (src:=src) (text:=text) pe) :
    PathOccurrences.evidence src text false = .ok (.registered (some a.s)) := by
  simp [PathOccurrences.evidence,a.role.capture,a.readable,pure,Except.pure,bind,Except.bind]

theorem Start.goal {src text : ByteArray} {pe} (a : Start (src:=src) (text:=text) pe) :
    PathOccurrences.goal src a.s text false = .ok (setMeaning a.s.meaning text false) := by
  have nz : (0:UInt8) ∉ text.data := by simpa using a.role.plain
  simp [PathOccurrences.goal,a.role.single,nz,a.role.visible,pure,Except.pure]

private def need' (p : Prop) [Decidable p] (name : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error name

def start {src text : ByteArray} (a : Resources {} src text) :
    Except String (Start (src:=src) (text:=text) a.file.parsed) := do
  let pe := a.file.parsed
  let ⟨roles,capture⟩ ← StoredNeeded.marked (pathNameSource src)
  let some s := roles | throw "no registered DYNAMIC roles"
  let ⟨(),names⟩ ← StoredNeeded.marked (commandSectionNames pe.elf)
  let ⟨shape⟩ ← need' (
    (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false ∧
    src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183) "expected ordinary AArch64 input"
  let ⟨plain⟩ ← need' (text.data.contains 0 = false ∧ InterpSection.visible text = text ∧ text.isEmpty = false) "expected literal path"
  let ⟨requested⟩ ← need' (hasRequestRole s text = true ∧ (normalize s.meaning == setMeaning s.meaning text false) = false ∧
    PathOccurrences.multiple s = false ∧ supported s = false) "expected changed single path with version roles"
  let ⟨cache?,cache⟩ ← StoredNeeded.marked (ResolutionCache.cacheOwner src pe.elf)
  let none := cache? | throw "source cache section"
  let ⟨notes,live⟩ ← StoredNeeded.marked (s.view.runtimeCacheNotes src)
  let [] := notes | throw "mapped cache present"
  let ⟨rs⟩ ← need' ((pathProgramReads src pe.elf).isEmpty = true) "program reads source path"
  let ⟨readable⟩ ← need' (s.worlds.any (fun (_,rs) => rs.any fun r => r.strings.any fun (tag,x) => pathTag tag && x.isNone) = false) "unreadable mapped path"
  return ⟨s,⟨a.file.read,names,shape.1,shape.2.1,shape.2.2.1,shape.2.2.2⟩,
    ⟨capture,requested.1,requested.2.1,plain.1,plain.2.1,plain.2.2,requested.2.2.1,requested.2.2.2⟩,
    cache,live,rs,readable⟩
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.Start.elected
