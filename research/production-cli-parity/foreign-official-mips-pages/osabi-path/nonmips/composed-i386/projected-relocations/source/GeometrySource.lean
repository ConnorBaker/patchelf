import ProjectedView
open Patchelf Elf ClassView StoredNeeded I386Insertion Fields.Columns
namespace I386Image
private instance : DecidableEq Format := fun ⟨w,b⟩ ⟨x,y⟩ => if h : w=x ∧ b=y then isTrue (by simp [h.1,h.2]) else isFalse (by intro e; cases e; exact h ⟨rfl,rfl⟩)
private instance : DecidableEq Span := fun ⟨p,n⟩ ⟨q,m⟩ => if h : p=q ∧ n=m then isTrue (by simp [h.1,h.2]) else isFalse (by intro e; cases e; exact h ⟨rfl,rfl⟩)
def getRead (r : Except String α) : Except String {v // r=.ok v} := match r with
  | .ok x => .ok ⟨x,rfl⟩
  | .error why => .error why

def demand (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def Model.enroll (p : Model) : Except String (PLift p.Frame) := do
  let ⟨good⟩ ← demand (p.move.file.len=p.move.payload.size ∧ p.cut≤p.src.size ∧
    p.move.file.pos+p.move.payload.size≤p.size ∧ 8≤p.cut ∧ Window p.cut p.advance p.move ⟨0,8⟩)
    "insertion or prefix span"
  let ⟨k,e⟩ ← getRead (identify (p.datum 8))
  let ⟨eq⟩ ← demand (k=p.format) "source class or endian"
  have enc := e.trans (congrArg Except.ok eq)
  let ⟨head⟩ ← demand (p.support p.format.header 0) "header origin"
  let ⟨hf⟩ ← demand (p.format.header.size≤p.size ∧ (p.h .kind=2 ∨ p.h .kind=3) ∧ p.h .version=1 ∧
    p.h .ehsize=p.format.header.size ∧ p.h .phentsize=p.format.program.size ∧
    p.h .shentsize=p.format.sectionTable.size ∧ p.h .shstrndx<p.h .shnum ∧
    p.h .phoff+p.h .phnum*p.h .phentsize≤p.size ∧ p.h .shoff+p.h .shnum*p.h .shentsize≤p.size)
    "projected header counts"
  let ⟨ph⟩ ← demand (∀ i : Fin (p.h .phnum), p.support p.format.program (p.h .phoff+i.val*p.h .phentsize)) "program origin"
  let ⟨sh⟩ ← demand (∀ i : Fin (p.h .shnum), p.support p.format.sectionTable (p.h .shoff+i.val*p.h .shentsize)) "section origin"
  let ⟨inside⟩ ← demand (∀ i : Fin (p.h .shnum), p.sh i .kind=8 ∨ p.sh i .offset+p.sh i .fileSize≤p.size) "projected section outside file"
  let ⟨names⟩ ← demand (∀ i : Fin p.v.sections.size, p.v.sections[i].name=0 ∨
    p.v.sections[i].name<(if p.h .shstrndx=0 then 0 else (p.v.sections[p.h .shstrndx]?.map (·.file.len)).getD 0)) "projected section name offset"
  return ⟨by
    obtain ⟨a,b,c,e,f⟩ := good
    obtain ⟨aa,bb,cc,dd,ee,ff,gg,hh,ii⟩ := hf
    exact ⟨⟨a,b,c⟩,e,f,enc,head,⟨aa,bb,cc,dd,ee,ff,gg,hh,ii⟩,ph,sh,inside,names⟩⟩

structure Geometry (p : Model) where
  pages : List LoadPages
  origin : Nat
  ext : Span
  parsed : view p.out=.ok p.v
  mapped : p.v.i386Pages p.out=some pages
  selected : p.v.i386ProgramRoles p.out pages=.ok [origin,origin]
  declared : p.v.dynamicExtents p.out origin=#[ext]

def Model.geometry (p : Model) (g : p.Frame) : Except String (Geometry p) := do
  let ⟨arch⟩ ← demand (p.h .machine=3 ∧ p.format.wide=false ∧ p.format.msb=false ∧
    ((p.datum 8)[7]?=some 0 ∨ (p.datum 8)[7]?=some 3)) "requires Linux i386"
  let ls := layers p.v p.ph
  let rs := progRows p.v p.ph
  let loads := rs.filter fun r => r .kind==1
  let ⟨align⟩ ← demand (loads.all (fun r => r .address%4096==r .offset%4096)=true) "incongruent source LOAD projection"
  match h : phtOrigins p.v.pht ls [some (mainPhtAddress p.v.pht loads),glibcPhtAddress p.v.pht rs ls] with
  | .error why => throw why
  | .ok os =>
    let ⟨same⟩ ← demand (os=[p.v.pht.pos,p.v.pht.pos]) "projected main/opened PHTs do not both select nominal"
    let ⟨fits⟩ ← demand (os.all (fun a => a+p.v.pht.len≤p.size)=true) "selected PHT outside file"
    let es := dynamic p.v p.ph
    let some x := es[0]? | throw "missing PT_DYNAMIC"
    let ⟨sole⟩ ← demand (es=#[x]) "multiple PT_DYNAMIC"
    have pub := p.program g
    have bound : p.out.size=p.size := placed_size _ _ g.install
    return ⟨ls,p.v.pht.pos,x,p.parsed g,
      electPages _ _ _ pub (p.linux g arch.1 arch.2.1 arch.2.2.1 arch.2.2.2),
      (electRoles _ _ _ _ pub align h (by simpa only [bound] using fits)).trans (congrArg Except.ok same),
      (electDynamic _ _ _ _ pub).trans sole⟩
end I386Image
#print axioms I386Image.Model.geometry
