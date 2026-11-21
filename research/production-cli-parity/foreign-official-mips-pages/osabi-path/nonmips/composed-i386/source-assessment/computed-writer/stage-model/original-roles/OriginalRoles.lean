import LinkedMeaning
import I386Roles
open Patchelf Elf ClassView StoredNeeded I386Image I386Process
namespace PoolAppend
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance DecidableEq for Format, RelocationTable

private theorem sourceRelocations (src : ByteArray) (p : Model) (s : Sample p (rows:=rows))
    (same : relocationViews src View.i386ProgramRoles DirectRelocations.sample =
      relocationViews p.src View.i386ProgramRoles DirectRelocations.sample)
    (grew : p.src.size < p.out.size) : retainRuntimeRelocations src p.out=.ok () := by
  have first := s.retained
  have ne : (p.src==p.out)=false := by apply Bool.eq_false_iff.mpr; intro eq; have h := congrArg ByteArray.size (eq_of_beq eq); omega
  unfold retainRuntimeRelocations at first ⊢
  rw [ne] at first
  simp only [Bool.false_eq_true,if_false] at first
  by_cases h : (src==p.out)=true
  · simp [h,pure,Except.pure]
  · simp only [if_neg h]
    unfold DirectRelocations.sample at same
    rw [same]; exact first

abbrev triple (r : Refs) := [r,r,r]

private theorem appendRole (rs : Refs) (absent : rs.any (fun (k,_) => k==15 || k==29)=false)
    (mk : tag=15 ∨ tag=29) (nonempty : text.isEmpty=false) :
    retained (rs.push (tag,InterpSection.visible text))=retained rs ∧
    paths (rs.push (tag,InterpSection.visible text))=wanted rs tag text := by
  have isPath : pathTag tag=true := by rcases mk with rfl|rfl <;> decide
  have noPath : rs.filter (fun row => pathTag row.1) = #[] := by
    apply Array.filter_eq_empty_iff.mpr
    intro a ha
    obtain ⟨i,h,rfl⟩ := Array.getElem_of_mem ha
    exact Array.any_eq_false.mp absent i h
  simp [retained,paths,wanted,isPath,noPath,nonempty,InterpSection.visible]

structure PublicRoles (src : ByteArray) (original : View) (p : Model) (tag : Nat) (text : ByteArray) where
  before : List Refs
  after : List Refs
  readBefore : original.stringRoles src=.ok before
  readAfter : p.v.stringRoles p.out=.ok after
  count : before.length=after.length
  each : ∀ pair ∈ before.zip after, retained pair.2=retained pair.1 ∧ paths pair.2=wanted pair.1 tag text
  relocs : retainRuntimeRelocations src p.out=.ok ()

def Prepared.publicRolesFromNames (src : ByteArray) (v : View) (o : Source staged text) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o))
    (linked : (q.stage.model o).v.dynamicStrings (q.stage.model o).out=.ok (q.refs.push (tag,InterpSection.visible text)))
    (run : runtimeStrings (q.stage.model o).v (q.stage.model o).out=.ok (q.refs.push (tag,InterpSection.visible text))) :
    Except String (PublicRoles src v (q.stage.model o) tag text) := do
  let p := q.stage.model o
  let ⟨orig,read⟩ ← getRead (v.stringRoles src)
  let ⟨before⟩ ← demand (orig=triple q.refs) "original linked or loaded names differ from staged names"
  let post := q.refs.push (tag,InterpSection.visible text)
  have coincident (i : Nat) : [i,i].eraseDups=[i] := by
    simp [List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
  have observed : runtimeStrings p.v p.out=.ok s.refs := by
    simp [runtimeStrings,s.geometry.mapped,View.i386ProgramOrigins,s.geometry.selected,
      coincident,s.mapped,Functor.map,Except.map,bind,Except.bind,need,pure,Except.pure,p]
  have mapped := s.mapped.trans (congrArg Except.ok (Except.ok.inj (observed.symm.trans run)))
  have all : p.v.stringRoles p.out=.ok (triple post) := by
    simp [View.stringRoles,linked,s.geometry.mapped,s.geometry.selected,mapped,triple,post,
      bind,Except.bind,pure,Except.pure,p]
  have sz := placed_size p.src p.ws s.frame.install
  have more := q.stage.positive
  have grew : p.src.size<p.out.size := by change staged.size<_; rw [sz]; exact Nat.lt_add_of_pos_right more
  have profile := q.profile
  have n := profile.2.2.2.1
  have t := profile.2.2.2.2.1
  have noPath := profile.2.2.2.2.2.1
  let rel : PLift (retainRuntimeRelocations src p.out=.ok ()) ← if h : src=staged then pure (PLift.up (by simpa only [h] using s.retained)) else do
    let ⟨x,old⟩ ← getRead (relocationViews src View.i386ProgramRoles DirectRelocations.sample)
    let ⟨y,mid⟩ ← getRead (relocationViews staged View.i386ProgramRoles DirectRelocations.sample)
    let ⟨same⟩ ← demand (x=y) "OS ABI changes relocation sample"
    pure <| PLift.up (sourceRelocations src p s (old.trans ((congrArg Except.ok same).trans mid.symm)) grew)
  return ⟨triple q.refs,triple post,before ▸ read,all,rfl,by
    intro pair h
    simp only [triple,List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.not_mem_nil,or_false,or_self] at h
    subst pair; exact appendRole q.refs noPath t n,
    rel.down⟩

def Prepared.publicRoles (src : ByteArray) (v : View) (o : Source staged text) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o)) := do
  let ⟨linked,run,_⟩ ← q.finishedNames o s
  q.publicRolesFromNames src v o s linked run
end PoolAppend
#print axioms PoolAppend.Prepared.publicRolesFromNames
