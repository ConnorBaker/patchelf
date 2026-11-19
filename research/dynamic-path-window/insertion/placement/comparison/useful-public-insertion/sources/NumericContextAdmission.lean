import NumericWindowAdmission
import StaticRoleAdmission
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument NameOnly.RuntimeCore
open GapInsertion StaticSites SectionVersions NamedSectionTable

/-- Election is performed entirely on the original boundary and the proposed section coordinates. -/
def electStatic (src : Buffer) (before : DirectBoundary.Boundary src) (placed : List Section) (di pi : Nat) :
    Except String StaticFacts := do
  let img := before.image
  let [tab] := img.sections.rows.filter fun r => field r .kind == 2 | throw "SYMTAB"
  let some oldStr := img.sections.rows[field tab .link]? | throw "old strings"
  let some newStr := placed[field tab .link]? | throw "planned strings"
  let some row := placed[pi]? | throw "planned pool"
  let [got] := (img.sections.rows.zip img.sections.names).filter (fun e => e.2.val == ".got".toUTF8.data.toList) | throw "GOT"
  let cells ← SymbolObservation.readCells src img.order (field oldStr .offset) (field oldStr .fileSize)
      (field tab .offset) (field tab .fileSize/24)
  let [(lc,i)] := cells.zipIdx.filter (fun e => label e.1) | throw "label"
  let [(dc,k)] := cells.zipIdx.filter (fun e => isSection img.order di e.1) | throw "dynamic section symbol"
  let [(pc,l)] := cells.zipIdx.filter (fun e => isSection img.order pi e.1) | throw "pool section symbol"
  return ⟨tab,oldStr,newStr,row,got.1,got.2,cells,lc,dc,pc,i,k,l⟩

/-- Successful source-only admission returns the actual proposition consumed by the public proof. -/
def admitContext (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (watch : InsertionContext.Watch) : Except String (PLift (NumericContextResources c watch)) := do
  let d := (versionLocations c).1
  let p := (versionLocations c).2
  let placed := ownedRows before d p
  let pairs := (sourceFields true src before mode path rx rw relro ri wi li di sym got ss ps).drop 17
  let x ← electStatic src before placed (dynamicIndex before) (poolIndex before)
  match hw : before.image.sections.rows.filter (watchRow watch) with
  | [wr] =>
    if old : (before.image.sections.rows.filter codeRow).all (codeRow? src ⟨[],[]⟩ before.image.programs) = true then
      if static : StaticSites.SourceInputs src before pairs placed (dynamicIndex before) (poolIndex before) d p
        (UInt64.ofNat d.address) (UInt64.ofNat p.address) x then
        if win : numericWindow? src before mode path rx rw relro ri wi li di sym got ss ps watch wr x.got x.gotName = true then
          if budget : sourceBacking true src before mode path rw relro wi li ≤ rw.address.val % 4096 then
            if pages : ([4096,16384,65536] : List Nat).all (fun page =>
              PageWindowResources.planned before.image.header src.size page
                (GlibcPHTObserver.scan page before.image.header.phoff.val before.image.header.phnum.val before.image.programs)
                rw rx wi ri (sourceBacking true src before mode path rw relro wi li) (requestedPoolSize before mode path)
                before.image.programs) = true then
              return ⟨⟨old,⟨wr,x,hw,static,(numericWindow?_iff c).mp win⟩,budget,List.all_eq_true.mp pages⟩⟩
            else throw "page views"
          else throw "RELRO budget"
        else throw "mapped retained windows"
      else throw "static role resources"
    else throw "source code reads"
  | _ => throw "watch selector"
end ElfDenotation.TypedGapInsertion.ContextReads
