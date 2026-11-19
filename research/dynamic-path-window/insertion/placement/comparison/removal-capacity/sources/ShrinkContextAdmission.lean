import ShrinkObserver
import ShrinkSpanAdmission
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation NameOnly.RuntimeCore SharedDocument
open SectionVersions GapInsertion TypedGapInsertion TypedGapInsertion.ContextReads SharedLoadGeometry NamedSectionTable GlibcPHTObserver

private def need (label : String) (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error label

private def single (label : String) (xs : List α) : Except String {a // xs = [a]} :=
  match xs with
  | [a] => .ok ⟨a,rfl⟩
  | _ => .error label

private def present (label : String) (x : Option α) : Except String {a // x = some a} :=
  match x with
  | some a => .ok ⟨a,rfl⟩
  | none => .error label

private def readWitness (x : Except String α) : Except String {a // x = .ok a} :=
  match x with
  | .ok a => .ok ⟨a,rfl⟩
  | .error msg => .error msg

def admitShrinkContext (src : Buffer) (before : DirectBoundary.Boundary src) (index : Nat) (watch : InsertionContext.Watch) :
    Except String (ContextInputs before index watch) := do
  let rows := before.image.sections.rows
  let ⟨w,hw⟩ ← single "watch" (rows.filter (watchRow watch))
  let ⟨(g,name),hg⟩ ← single "GOT" ((rows.zip before.image.sections.names).filter gotName)
  let ⟨live⟩ ← need "watch size" (0 < watch.size)
  let ⟨wp⟩ ← need "watch interval" (windowSpan? before index watch.address watch.size (field w .offset) = true)
  let ⟨gk⟩ ← need "GOT kind" (field g .kind ≠ 6)
  let ⟨gp⟩ ← need "GOT interval" (windowSpan? before index (field g .address) 8 (field g .offset) = true)
  let ⟨cd⟩ ← need "code intervals" ((rows.filter codeRow).all (codeSpan? before index) = true)
  let ⟨tab,ht⟩ ← single "SYMTAB" (rows.filter fun r => field r .kind == 2)
  let ⟨str,hs⟩ ← present "linked static strings" (rows[field tab .link]?)
  let ⟨pool,hp⟩ ← present "linked dynamic strings" (rows[field before.image.layout.sectionRow .link]?)
  let ⟨stride⟩ ← need "symbol stride" (field tab .entrySize = 24)
  let ⟨whole⟩ ← need "symbol count" (field tab .fileSize % 24 = 0)
  let ⟨strKind⟩ ← need "static string kind" (field str .kind = 3)
  let ⟨cells,hc⟩ ← readWitness (readCells src before.image.order (field str .offset) (field str .fileSize)
    (field tab .offset) (field tab .fileSize/24))
  let ⟨ct⟩ ← need "static symbol interval" (Clear before index (field tab .offset) ((field tab .fileSize/24)*24))
  let ⟨cs⟩ ← need "static string interval" (Clear before index (field str .offset) (field str .fileSize))
  let ⟨pk⟩ ← need "pool kind" (field pool .kind ≠ 6)
  let ⟨dk⟩ ← need "DYNAMIC section kind" (field before.image.layout.sectionRow .kind = 6)
  let ⟨oc⟩ ← need "source code reads" ((rows.filter codeRow).all (codeRow? src ⟨[],[]⟩ before.image.programs) = true)
  let ⟨(sym,got,ss),sites⟩ ← readWitness (PathWindowEdit.qualifiedSites src before)
  let ⟨go⟩ ← need "GOT origin" (field g .offset = got)
  let ⟨q,site⟩ ← readWitness (PathWindowEdit.poolSectionSite src before)
  let ⟨owner⟩ ← need "short DYNAMIC writable owner" (shortOwner? before = true)
  let ⟨pg⟩ ← need "page views" (([4096,16384,65536] : List Nat).all (fun page =>
    let a := scan page before.image.header.phoff.val before.image.header.phnum.val before.image.programs
    PageWindowResources.resources before.image.header src.size page a
      (before.image.programs.map (PageWindowResources.row before.image.header src.size page a))) = true)
  return ⟨w,g,name,⟨hw,live,windowSpan_ok wp,hg,gk,windowSpan_ok gp,fun r m => codeSpan_ok (List.all_eq_true.mp cd r m)⟩,
    tab,str,pool,cells,ht,hs,stride,whole,strKind,hc,ct,cs,hp,pk,dk,oc,
    ⟨sym,ss,go ▸ sites⟩,⟨q,site⟩,shortOwner_ok owner,List.all_eq_true.mp pg⟩
end ElfDenotation.SameRootShrink
