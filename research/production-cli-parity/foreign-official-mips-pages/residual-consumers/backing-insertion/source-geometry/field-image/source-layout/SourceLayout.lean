import SelectedWrites
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
structure Origins where
  v : View
  dyn : ClassView.Section
  pool : ClassView.Section
  ds : Nat
  di : Nat
  load : Nat
  pathRow : Nat
  tableRow : Nat
  sizeRow : Nat
abbrev Origins.f (o : Origins) := o.v.format
def Origins.prog (o : Origins) (b : ByteArray) (i : Nat) := o.f.field b o.f.program (o.v.phBase i)
def Origins.owner (o : Origins) (b : ByteArray) := o.prog b o.load
def Origins.cut (o : Origins) (b : ByteArray) := o.owner b .offset+o.owner b .fileSize
def Origins.virt (o : Origins) (b : ByteArray) := o.owner b .address+o.owner b .fileSize
def Origins.align (o : Origins) (b : ByteArray) := max 1 (o.f.field b o.f.sectionTable (o.v.shBase o.ds) .alignment)
def Origins.move (o : Origins) (b text : ByteArray) : Move :=
  let pos := Layout.roundUp (o.cut b) (o.align b)
  let bytes := o.pool.file.bytes b ++ text.push 0
  ⟨o.ds,o.pool,⟨pos,bytes.size⟩,o.virt b+pos-o.cut b,bytes⟩
def Origins.area (o : Origins) (b text : ByteArray) : Span :=
  let m := o.move b text
  ⟨o.cut b,m.file.pos+m.file.len-o.cut b⟩
def Origins.va (o : Origins) (b text : ByteArray) : Span := ⟨o.virt b,(o.area b text).len⟩
def Origins.base (o : Origins) (i : Nat) := o.dyn.file.pos+i*o.f.dynamic.size
def Origins.row (o : Origins) (b : ByteArray) (i : Nat) := o.f.field b o.f.dynamic (o.base i)
def Origins.ids (o : Origins) (b : ByteArray) := (Array.range (o.dyn.file.len/o.f.dynamic.size)).takeWhile (fun i => o.row b i .tag != 0)
def Origins.loads (o : Origins) (b : ByteArray) := o.v.segments.zipIdx.filterMap fun (p,i) =>
  if p.kind==1 && o.pool.addr≥o.prog b i .address && o.pool.addr+o.pool.file.len≤o.prog b i .address+p.file.len &&
    p.file.pos+o.pool.addr==o.pool.file.pos+o.prog b i .address then some i else none
def Origins.clear (o : Origins) (b text : ByteArray) (page i : Nat) := i≠o.load → o.prog b i .kind=1 →
  ∀ g ∈ [page,max page (max (o.owner b .alignment) (o.prog b i .alignment))],
    let p := o.prog b i
    let lo := p .address/g*g
    let hi := Layout.roundUp (p .address+p .memorySize) g
    (o.va b text).overlaps ⟨lo,hi-lo⟩ = false

structure SourceLayout (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (page : Nat) : Prop where
  header : view b=.ok o.v
  dynamic : o.v.section b ".dynamic"=.ok o.dyn
  strings : o.v.section b ".dynstr"=.ok o.pool
  poolOrdinal : uniqueIndex o.v.sections (· == o.pool) "dynamic string pool"=.ok o.ds
  roles : o.v.dynamicStrings b=.ok refs
  class_ : o.f.wide=false
  machine : o.f.field b o.f.header 0 .machine=8
  cache : (o.v.section b ".note.nixos.ldcache").isOk=false
  textNonempty : text.isEmpty=false
  mapped : runtimeStrings o.v b=.ok refs
  pool : (o.ds==o.dyn.link && o.pool.kind==3 && o.dyn.kind==6 && o.ds != o.v.names &&
    o.pool.file.len>0 && b[o.pool.file.pos+o.pool.file.len-1]?==some 0)=true
  dynOrdinal : uniqueIndex o.v.segments (·.kind==2) "runtime DYNAMIC"=.ok o.di
  declared : (o.prog b o.di .offset==o.dyn.file.pos && o.prog b o.di .address==o.dyn.addr &&
    o.prog b o.di .fileSize==o.dyn.file.len)=true
  owner : o.loads b=#[o.load]
  permissions : (o.owner b .fileSize==o.owner b .memorySize && o.owner b .flags &&& 6==4)=true
  cut : (o.v.ehdr.pos+o.v.ehdr.len≤o.cut b ∧ o.v.pht.pos+o.v.pht.len≤o.cut b)
  alignment : (o.move b text).addr % o.align b=0
  width : o.virt b+(o.area b text).len ≤ 256^o.f.word
  fileRoom : FitsGeometry o.v b (o.area b text) (max 1 page) (fun _ => False)
  bss : (o.v.sections.any fun s => s.kind==8 && (o.va b text).overlaps ⟨s.addr,s.file.len⟩)=false
  loads : ∀ i : Fin o.v.segments.size, o.clear b text (max 1 page) i
  protection : Layout.roundUp (o.virt b) (max 1 page)=Layout.roundUp (o.virt b+(o.area b text).len) (max 1 page)
  path : uniqueIndex (o.ids b) (fun i => o.row b i .tag==15 || o.row b i .tag==29) "source string row"=.ok o.pathRow
  tab : uniqueIndex (o.ids b) (fun i => o.row b i .tag==5) "DT_STRTAB"=.ok o.tableRow
  size : uniqueIndex (o.ids b) (fun i => o.row b i .tag==10) "DT_STRSZ"=.ok o.sizeRow
  poolAddress : o.row b o.tableRow .value=o.pool.addr
  poolSize : o.row b o.sizeRow .value=o.pool.file.len
  moved : MoveRights o.v b (o.move b text) o.load (o.owner b .fileSize+(o.area b text).len)
  symbols : SourceOwners o.v b (o.move b text)
  rows : RowRights o.f b.size (o.base o.tableRow) (o.base o.sizeRow) (o.base o.pathRow)
    (o.move b text).addr (o.move b text).payload.size 15 o.pool.file.len
end Patchelf.Research.Growth
