import OnePass
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Reback

def dynamicPool (v : View) : Except String Span := do
  let i ← uniqueIndex v.sections (·.kind == 6) "DYNAMIC section"
  let some d := v.sections[i]? | throw "missing DYNAMIC section"
  let some s := v.sections[d.link]? | throw "missing linked string pool"
  need (s.kind == 3) "linked owner is not a string pool"
  return s.file

def linkedBytes (b : ByteArray) := do
  let s ← view b >>= dynamicPool
  return s.bytes b

private theorem entire {out pool : ByteArray} {p : Nat} (len : p+pool.size ≤ out.size)
    (cells : ∀ i, i < pool.size → out[p+i]?=pool[i]?) :
    Span.bytes ⟨p,pool.size⟩ out=pool := by
  apply ByteArray.ext_getElem
  · simp [Span.bytes,ByteArray.size_extract]; omega
  · intro i _ hi
    have hi' : p+i < out.size := by omega
    have read := cells i hi
    rw [getElem?_pos out (p+i) hi',getElem?_pos pool i hi] at read
    simpa [Span.bytes,ByteArray.getElem_eq_getElem_data,ByteArray.data_extract] using Option.some.inj read

def Contract (src raw : ByteArray) (g : Geometry) (force : Bool) (modes : List ProgramTableUse) : Prop :=
  ∃ out, rebackPath src raw force=.ok out ∧ linkedBytes out=.ok (livePool g src raw) ∧
    (∀ i, i < g.old.size+1 → out[g.pool.file.pos+g.index+i]? = some 0) ∧
    ∀ mode ∈ modes, ∀ p, afterStop g ≤ p → p < throughProgram g →
      ∃ a b v, observed src mode (address g p)=.ok (a,v) ∧ observed out mode (address g p)=.ok (b,v)

private abbrev witness (run : Except String α) : Except String {x // run=.ok x} :=
  MonadAttach.attach (m := ExceptT String Id) run

def checks (src : ByteArray) (q : Demands) (g : Geometry) (size lo hi : Nat) (stable : Span) (mode : ProgramTableUse) : Bool := (do
  let (old,_) ← world src mode
  let (next,_) ← selected q size mode
  return transport old next g src size lo hi stable).toOption == some true

private theorem modeCertified {src q g size lo hi s mode} (ok : checks src q g size lo hi s mode=true) :
    ∃ old n next m, world src mode=.ok (old,n) ∧ selected q size mode=.ok (next,m) ∧
      transport old next g src size lo hi s=true := by
  unfold checks at ok
  cases ow : world src mode with
  | error err => simp [ow,bind,Except.bind,Except.toOption] at ok
  | ok a =>
    obtain ⟨old,n⟩ := a
    cases sw : selected q size mode with
    | error err => simp [ow,sw,bind,Except.bind,Except.toOption] at ok
    | ok b =>
      obtain ⟨next,m⟩ := b
      refine ⟨_,_,_,_,rfl,rfl,?_⟩
      simpa [ow,sw,bind,Except.bind,Except.toOption,pure,Except.pure] using ok

private theorem spanEq (s : Span) (p n : Nat) (h : s.pos=p ∧ s.len=n) : s=⟨p,n⟩ := by
  cases s; obtain ⟨rfl,rfl⟩ := h; rfl

def viewsCheck (src : ByteArray) (q : Demands) (g : Geometry) (size lo hi : Nat) (s : Span)
    (original next : View) (mode : ProgramTableUse) : Bool := (do
  let (old,_) ← InitialLoadTail.activation original src mode
  let (new,_) ← atView q size next mode
  return transport old new g src size lo hi s).toOption == some true

private theorem usingViews {src q g size lo hi s old next} (a : view src=.ok old) (b : preview q size=.ok next) :
    checks src q g size lo hi s = viewsCheck src q g size lo hi s old next := by
  funext mode
  simp [checks,viewsCheck,world,selected,a,b,bind,Except.bind]

theorem certified {src raw g force stable q f v} {modes : List ProgramTableUse}
    (e : fromSource src raw pure=.ok g) (room : Room g src)
    (first : g.load.pos ≤ afterStop g) (last : throughProgram g ≤ src.size)
    (pass : planned g src raw force (afterStop g) (throughProgram g) stable=.ok q)
    (big : 64 ≤ sizeOfPlan g src raw) (id : identify (slice q (sizeOfPlan g src raw) 0 64)=.ok f)
    (pv : preview q (sizeOfPlan g src raw)=.ok v)
    (link : dynamicPool v=.ok ⟨src.size+g.shift,(livePool g src raw).size⟩)
    (all : modes.all (checks src q g (sizeOfPlan g src raw) (afterStop g) (throughProgram g) stable)=true) :
    Contract src raw g force modes := by
  let lo := afterStop g; let hi := throughProgram g
  obtain ⟨rs,ks,sh⟩ := projections pass
  obtain ⟨out,action,erase,pool,same⟩ := valueLaw src raw g force q lo hi stable e room
    first last rs ks sh big id
  obtain ⟨y,wy,sz,byts⟩ := shadow_exact room raw force q sh
  have step : rebackPath src raw force=.ok y := by rw [real,source_bind,e]; exact wy
  rw [action] at step; cases step
  have fresh := preview_eq byts (by rw [sz]; exact big) (by rw [sz]; exact id)
  have vw : view out = .ok v := by rwa [sz,pv] at fresh
  refine ⟨out,action,?_,erase,?_⟩
  · simp [linkedBytes,vw,link,bind,Except.bind,pure,Except.pure]
    exact entire (by omega) pool
  · intro mode member
    obtain ⟨old,n,next,m,ow,sw,ok⟩ := modeCertified (List.all_eq_true.mp all mode member)
    exact same mode old n next m ow sw ok

def qualify (src raw : ByteArray) (force : Bool) (stable : Span) (modes : List ProgramTableUse) :
    Except String {g // Contract src raw g force modes} := do
  let ⟨g,e⟩ ← witness (fromSource src raw pure)
  let lo := afterStop g; let hi := throughProgram g; let size := sizeOfPlan g src raw
  if geom : g.load.pos+g.load.len=src.size ∧ g.load.len ≤ g.shift ∧ g.pool.file.pos+g.index+g.old.size+1 ≤ src.size ∧
      g.load.pos ≤ lo ∧ hi ≤ src.size ∧ 64 ≤ size then
    let room : Room g src := ⟨geom.1,geom.2.1,geom.2.2.1⟩
    let ⟨q,pass⟩ ← witness (planned g src raw force lo hi stable)
    let ⟨f,id⟩ ← witness (identify (slice q size 0 64))
    let ⟨v,pv⟩ ← witness (preview q size)
    let ⟨original,vo⟩ ← witness (view src)
    let ⟨span,bySpan⟩ ← witness (dynamicPool v)
    if offsets : span.pos=src.size+g.shift ∧ span.len=(livePool g src raw).size then
      have link : dynamicPool v=.ok ⟨src.size+g.shift,(livePool g src raw).size⟩ := by
        exact bySpan.trans (congrArg Except.ok (spanEq _ _ _ offsets))
      if all : modes.all (viewsCheck src q g size lo hi stable original v) then
        return ⟨g,certified e room geom.2.2.2.1 geom.2.2.2.2.1 pass geom.2.2.2.2.2 id pv link (by rw [usingViews vo pv]; exact all)⟩
      else throw "unlicensed post-NULL virtual read"
    else throw "predicted DYNAMIC owner does not select the live pool"
  else throw "unlicensed second-backing geometry"

end Reback
