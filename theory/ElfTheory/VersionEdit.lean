import ElfTheory.NeededPool
import ElfTheory.VersionOwners

namespace ElfTheory.VersionEdit
open Editor.Header NeededRead VersionOwners

def demand (op : Role → ByteArray → ByteArray) (r : Ref) : NeededPool.Family.Demand :=
  ⟨(r.word.pos,r.word.len),r.pool,op r.role⟩

def transform? (src : ByteArray) (op : Role → ByteArray → ByteArray) (writable : Area) (keep : List Nat := []) := do
  let l ← VersionOwners.route src
  NeededPool.Family.realize? src l l.refs (demand op) writable keep

theorem transform_iff : (transform? src op w keep).isSome ↔ ∃ l, VersionOwners.route src = some l ∧
    NeededPool.Family.Source src l l.refs (demand op) w keep := by
  cases h : VersionOwners.route src <;> simp [transform?,h,NeededPool.Family.realizes_iff]

/-- Additional original queries may contribute their read spans to the frame.
    The same inverse solves all role demands on the resulting permissions. -/
theorem from_layout {address : Address} (src : ByteArray) (elected : VersionOwners.routeAt address src = some l)
    (extra : List Area) (source : NeededPool.Family.Source src {l with frame := extra ++ l.frame}
      l.refs (demand op) w keep) :
    ∃ out xs, NeededPool.Family.realize? src {l with frame := extra ++ l.frame}
        l.refs (demand op) w keep = some out ∧ out.size = src.size ∧
      (∀ a ∈ extra, a.bytes out = a.bytes src) ∧ (∀ i ∈ keep, out[i]? = src[i]?) ∧
      VersionOwners.routeAt address out = some l ∧ observeAt address src = some xs ∧
      observeAt address out = some (xs.map fun (role,x) => (role,op role x)) := by
  obtain ⟨out,built,size,frame,retained,mapped⟩ :=
    NeededPool.Family.from_layout src source (routeWith_bounds elected).2.2
  obtain ⟨xs,before,after⟩ := NeededPool.mappedNames (ps := l.refs) (old := observeRef src) (new := observeRef out)
      (sub := fun (role,x) => (role,op role x)) (by
    intro r hr
    obtain ⟨x,hx,hy⟩ := mapped r hr
    change r.name src = some x at hx
    change r.name out = some (op r.role x) at hy
    exact ⟨(r.role,x),congrArg (Option.map (r.role,·)) hx,congrArg (Option.map (r.role,·)) hy⟩)
  have fresh : VersionOwners.routeAt address out = some l := routeWith_stable elected size fun a ha => frame a (List.mem_append_right _ ha)
  exact ⟨out,xs,built,size,fun a ha => frame a (List.mem_append_left _ ha),retained,fresh,
    by simpa [observeAt,observeWith,elected] using before,by simpa [observeAt,observeWith,fresh] using after⟩

/-- Source feasibility suffices for the same role-indexed reader on both complete files.
    An unchanged spelling may occupy different storage in the result. -/
theorem transform_realizes (src : ByteArray) (elected : VersionOwners.route src = some l)
    (source : NeededPool.Family.Source src l l.refs (demand op) w keep) :
    ∃ out xs, transform? src op w keep = some out ∧ out.size = src.size ∧
      (∀ i ∈ keep, out[i]? = src[i]?) ∧ observe src = some xs ∧
      observe out = some (xs.map fun (role,x) => (role,op role x)) := by
  obtain ⟨out,xs,built,size,_,kept,_,before,after⟩ := from_layout src elected [] source
  exact ⟨out,xs,by simpa [transform?,elected] using built,size,kept,before,after⟩

/-- Substitution on declarations retains the original spelling of each search path. -/
def change (sub : ByteArray → ByteArray) : Role → ByteArray → ByteArray
  | .runpath | .rpath => id
  | .needed | .owner | .linkedOwner => sub

def edit? (src : ByteArray) (sub : ByteArray → ByteArray) (writable : Area) (keep : List Nat := []) :=
  transform? src (change sub) writable keep

def replace? (src old newName : ByteArray) (writable : Area) (keep : List Nat := []) :=
  edit? src (fun name => if name = old then newName else name) writable keep

theorem edit_iff : (edit? src sub w keep).isSome ↔ ∃ l, VersionOwners.route src = some l ∧
    NeededPool.Family.Source src l l.refs (demand (change sub)) w keep :=
  transform_iff

theorem realizes (src : ByteArray) (elected : VersionOwners.route src = some l)
    (source : NeededPool.Family.Source src l l.refs (demand (change sub)) w keep) :
    ∃ out xs, edit? src sub w keep = some out ∧ out.size = src.size ∧
      (∀ i ∈ keep, out[i]? = src[i]?) ∧ observe src = some xs ∧
      observe out = some (xs.map fun (role,x) => (role,change sub role x)) :=
  transform_realizes src elected source

end ElfTheory.VersionEdit
