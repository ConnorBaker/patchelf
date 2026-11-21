module
public import OSPathFrame
import all OSPathFrame
public import Patchelf.Elf.SourceInsertion.Prefix
public import Patchelf.Elf.SourceInsertion.Headers

@[expose] public section
open Patchelf.Elf ClassView StoredRunpath Fields.Columns
namespace PackageRpath.Payload

abbrev hrow (src : ByteArray) (f : Format) := f.field src f.header 0
abbrev progs (src : ByteArray) (f : Format) : Span := ⟨hrow src f .phoff,hrow src f .phnum*hrow src f .phentsize⟩
abbrev sects (src : ByteArray) (f : Format) : Span := ⟨hrow src f .shoff,hrow src f .shnum*hrow src f .shentsize⟩

def headerWindows (src : ByteArray) (f : Format) : List Span :=
  [⟨0,f.header.size⟩,progs src f,sects src f]

private theorem fields {src out : ByteArray} {area : Span} (fits : area.pos+area.len ≤ src.size)
    (size : out.size=src.size) (same : area.bytes out=area.bytes src)
    (f : Format) (schema : Schema) (base : Nat) (lo : area.pos≤base)
    (hi : base+schema.size≤area.pos+area.len) :
    f.field out schema base=f.field src schema base := by
  funext slot
  have bounds := schema.locate_bounds base slot
  exact area.read_congr same fits size f _ _ (by omega) (by omega)

private theorem tableFields (f : Format) (schema : Schema) (pos count stride : Nat)
    (fits : pos+count*stride ≤ src.size) (size : out.size=src.size)
    (same : (Span.mk pos (count*stride)).bytes out=(Span.mk pos (count*stride)).bytes src)
    (width : stride=schema.size) (i : Nat) (member : i<count) :
    f.field out schema (pos+i*stride)=f.field src schema (pos+i*stride) := by
  apply fields fits size same _ _ _ (Nat.le_add_right ..)
  have room := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt member)
  simpa [←width,Nat.succ_mul,Nat.add_assoc] using Nat.add_le_add_left room pos

/-- Preserve the actual header interpreter from bounded original metadata windows. -/
theorem sameView (src out : ByteArray) (f : Format) (encoding : identify src=.ok f)
    (size : out.size=src.size) (frames : ∀ s ∈ headerWindows src f,
      s.pos+s.len≤src.size ∧ s.bytes out=s.bytes src) :
    view out=view src := by
  have hd := frames ⟨0,f.header.size⟩ (by simp [headerWindows])
  have ht : f.field out f.header 0=f.field src f.header 0 :=
    fields hd.1 size hd.2 _ _ _ (by simp) (by simp)
  have seven : 7≤f.header.size := by rcases f with ⟨w,b⟩; cases w <;> cases b <;> decide
  have equalHeader : out.extract 0 f.header.size=src.extract 0 f.header.size := by simpa only [Span.bytes,Nat.zero_add] using hd.2
  have e := (identify_prefix (src:=out) seven).symm.trans ((congrArg identify equalHeader).trans ((identify_prefix seven).trans encoding))
  have p := frames (progs src f) (by simp [headerWindows])
  have s := frames (sects src f) (by simp [headerWindows])
  have pfields := tableFields f f.program (hrow src f .phoff) (hrow src f .phnum) (hrow src f .phentsize) p.1 size p.2
  have sfields := tableFields f f.sectionTable (hrow src f .shoff) (hrow src f .shnum) (hrow src f .shentsize) s.1 size s.2
  unfold view
  simp [viewTables,e,encoding,bind,Except.bind,pure,Except.pure,size,ht]
  iterate 8
    apply ite_congr rfl ?_ (fun _ => rfl)
    intro _
  congr 1
  · apply List.forIn'_congr rfl rfl
    intro i hi acc
    dsimp only
    rw [pfields (by assumption) i (by simpa using hi)]
  · funext acc
    congr 1
    apply List.forIn'_congr rfl rfl
    intro i hi a
    dsimp only
    rw [sfields (by assumption) i (by simpa using hi)]

def Observed (src out : ByteArray) : Prop :=
  ∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads out = .ok b ∧ (a == b) = true

theorem payloadsOn {src out : ByteArray} (v : View) (before : view src=.ok v)
    (after : view out=.ok v) (size : out.size=src.size)
    (reads : ∀ s ∈ payloadSpans v, s.pos+s.len≤src.size ∧ s.bytes out=s.bytes src) :
    Observed src out := by
  unfold Observed
  rw [as_loop before,as_loop after]
  obtain ⟨a,b,old,new,ab,_⟩ := loop_frame src out v.segments.toList #[] #[] size.symm (by simp) (by simp)
    (by intro p hp os; have read := reads p.file (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,os⟩,rfl⟩)
        exact ⟨by simpa [Span.within] using read.1,read.2.symm⟩)
  exact ⟨a,b,old,new,ab⟩

end PackageRpath.Payload
