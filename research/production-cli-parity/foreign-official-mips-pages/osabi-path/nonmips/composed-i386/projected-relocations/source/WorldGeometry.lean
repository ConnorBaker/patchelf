import Headers
import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView Fields.Columns
namespace I386Image
abbrev progRows (v : View) (p : Nat → Values) := (List.range v.segments.size).map p
def layers (v : View) (p : Nat → Values) :=
  ((List.range v.segments.size).filter fun i => p i .kind==1).map fun i => loadPages 4096 (p i)

theorem electPages (v : View) (b : ByteArray) (p : Nat → Values)
    (ph : ∀ i<v.segments.size, v.format.field b v.format.program (v.phBase i)=p i)
    (linux : v.linuxI386 b=true) : v.i386Pages b = some (layers v p) := by
  let rows := fun i => v.format.field b v.format.program (v.phBase i)
  have filt : (List.range v.segments.size).filter (fun i => rows i .kind==1) =
      (List.range v.segments.size).filter (fun i => p i .kind==1) := by
    apply List.filter_congr; intro i hi; rw [show rows i=p i from ph i (List.mem_range.mp hi)]
  have same : ((List.range v.segments.size).filter fun i => p i .kind==1).map (fun i => loadPages 4096 (rows i))=
      layers v p := by
    apply List.map_congr_left
    intro i hi
    rw [show rows i=p i from ph i (List.mem_range.mp (List.mem_filter.mp hi).1)]
  unfold View.i386Pages
  simp only [linux,guard,ite_true,bind_pure_comp]
  change some (((List.range v.segments.size).filter (fun i => rows i .kind==1)).map
    (fun i => loadPages 4096 (rows i)))=_
  rw [filt,same]

theorem electRoles (v : View) (b : ByteArray) (p : Nat → Values) (ls : List LoadPages)
    (ph : ∀ i<v.segments.size, v.format.field b v.format.program (v.phBase i)=p i)
    (congruent : ((progRows v p).filter fun r => r .kind==1).all
      (fun r => r .address%4096==r .offset%4096)=true)
    (selected : phtOrigins v.pht ls [some (mainPhtAddress v.pht ((progRows v p).filter fun r => r .kind==1)),
      glibcPhtAddress v.pht (progRows v p) ls]=.ok origins)
    (fits : origins.all (fun pos => pos+v.pht.len≤b.size)=true) :
    v.i386ProgramRoles b ls=.ok origins := by
  have same : (List.range v.segments.size).map (fun i => v.format.field b v.format.program (v.phBase i))=progRows v p := by
    apply List.map_congr_left; intro i ki; exact ph i (List.mem_range.mp ki)
  simp [View.i386ProgramRoles,same,congruent,selected,fits,need,bind,Except.bind,pure,Except.pure]

def dynamic (v : View) (p : Nat → Values) := (Array.range v.segments.size).filterMap fun i =>
  if p i .kind==2 then some (Span.mk (p i .address) (p i .fileSize)) else none
theorem electDynamic (v : View) (b : ByteArray) (p : Nat → Values) (o : Nat)
    (ph : ∀ i<v.segments.size, v.format.field b v.format.program (o+i*v.format.program.size)=p i) :
    v.dynamicExtents b o=dynamic v p := by
  unfold View.dynamicExtents dynamic
  have maps : (Array.range v.segments.size).map (fun i => v.format.field b v.format.program (o+i*v.format.program.size)) =
      (Array.range v.segments.size).map p := by
    apply Array.map_congr_left
    intro i hi
    exact ph i (by simpa using hi)
  have roles := congrArg (fun (rs : Array Values) => rs.filterMap fun row =>
    if row .kind==2 then some (Span.mk (row .address) (row .fileSize)) else none) maps
  simpa only [Array.filterMap_map] using roles
end I386Image
#print axioms I386Image.electRoles
