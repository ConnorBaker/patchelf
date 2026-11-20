import DemandSupport
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace VersionSupport
private def fact (P : Prop) [Decidable P] (why : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why
private def license (b : ByteArray) (ws : Words) (ss : List Span) := fact (Licensed b ws ss) "unlicensed original version read"
def allFacts {P : α → Prop} (get : (x : α) → Except String (PLift (P x)))
    (xs : List α) : Except String (PLift (∀ x ∈ xs, P x)) :=
  let rec go (rest : List α) (finish : (∀ x ∈ rest, P x) → ∀ x ∈ xs, P x) :
      Except String (PLift (∀ x ∈ xs, P x)) :=
    match rest with
    | [] => .ok ⟨finish (by simp)⟩
    | x::tail => do
      let ⟨head⟩ ← get x
      go tail (fun kept => finish (by simpa only [List.forall_mem_cons] using And.intro head kept))
  go xs id

def wordResource (src : ByteArray) (ws : Words) (f : Format) (s w : Span) (st : StringTable) :
    Except String (PLift (WordResource src ws f s w st)) := do
  let ⟨n⟩ ← license src ws [w]
  let ⟨(r,rs),old⟩ ← marked ((requirementAt f s ⟨true,w,st,st⟩).run src)
  let ⟨aux⟩ ← license src ws rs
  return ⟨⟨n,r,rs,old,aux⟩⟩

def entry (src : ByteArray) (ws : Words) (v : View) (p : Section × Nat) :
    Except String (PLift (p.1.kind = 0x6ffffffe → EntryResource v src ws p.1 p.2)) := do
  if h : p.1.kind = 0x6ffffffe then
    let f := v.format
    let ⟨info⟩ ← license src ws [f.sectionTable.locate .info (v.shBase p.2)]
    let ⟨pool,sel⟩ ← stored (v.sections[p.1.link]?)
    let ⟨bytes⟩ ← license src ws [pool.file]
    let ⟨(words,rs),old⟩ ← marked ((versions f p.1.file p.1.file.pos (f.field src f.sectionTable (v.shBase p.2) .info)).run src)
    let ⟨parent⟩ ← license src ws rs
    let ⟨children⟩ ← allFacts (fun w => wordResource src ws f p.1.file w ⟨pool.file.bytes src⟩) words
    return ⟨fun _ => ⟨info,fun _ hp => by
      obtain rfl := Option.some.inj (hp.symm.trans sel)
      exact ⟨bytes,words,rs,old,parent,children⟩⟩⟩
  else return ⟨fun hh => False.elim (h hh)⟩

def virtualFrame (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (a n : Nat)
    (one : (s : Span) → Except String (PLift (physical src ws s)) := fun s => license src ws [s]) :
    Except String (PLift (VirtualFrame src ws v ls a n)) := do
  match h : v.runtimeOrigin (some ls) src a n with
  | .ok area =>
    let ⟨q⟩ ← one area
    return ⟨by simpa [VirtualFrame,h] using q⟩
  | .error _ =>
    let verify (i : Fin n) : Except String (PLift (∀ p, initialOffset ls src.size (a+i.val) = .ok (some p) → physical src ws ⟨p,1⟩)) := do
      let ⟨selected,read⟩ ← marked (initialOffset ls src.size (a+i.val))
      match hs : selected with
      | none => return ⟨fun p hp => by simp [read] at hp⟩
      | some off =>
        let ⟨ok⟩ ← one ⟨off,1⟩
        return ⟨fun p hp => by
          obtain rfl := Option.some.inj (Except.ok.inj (hp.symm.trans read))
          exact ok⟩
    let ⟨points⟩ ← allFacts verify (List.finRange n)
    return ⟨by simp only [VirtualFrame,h]; exact fun i => points i (by simp)⟩

def auxFrame (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (st : StringTable) (va : Nat) :
    (n : Nat) → Except String (PLift (AuxFrame v src ws ls st va n))
  | 0 => .ok ⟨trivial⟩
  | n+1 => do
    let ⟨kept⟩ ← virtualFrame src ws v ls va 16
    let ⟨raw,rd⟩ ← marked (v.runtimeBytes (some ls) src va 16)
    let ⟨(value,next),get⟩ ← marked (auxiliaryAt v.format ⟨true,⟨0,4⟩,st,st⟩ raw (n == 0))
    let ⟨rest⟩ ← auxFrame src ws v ls st (va+next) n
    return ⟨⟨kept,raw,value,next,rd,get,rest⟩⟩

def step (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (st : StringTable) (domain : List Nat) (va : Nat) :
    Except String (PLift (Nonempty (StepData v src ws ls st domain va))) := do
  let ⟨raw,read⟩ ← marked (v.runtimeBytes (some ls) src va 16)
  let ⟨keep⟩ ← virtualFrame src ws v ls va 16
  let ⟨(rev,count),desc⟩ ← marked (descriptor v.format (raw.extract 0 4) (v.format.read raw 8 4) src.size)
  let ⟨aux⟩ ← auxFrame src ws v ls st (va+v.format.read raw 8 4) count
  let n := v.format.read raw 12 4
  let ⟨next⟩ ← fact (n ≠ 0 → va+n ∈ domain) "next mapped record absent"
  return ⟨⟨⟨raw,read,keep,fun _ _ h => by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (h.symm.trans desc))
    exact aux,next⟩⟩⟩

def roleResource (src : ByteArray) (ws : Words) (v : View) (k : RoleKey) :
    Except String (PLift (∃ t a, ∃ domain : List Nat, k.2.1 = #[(t,a)] ∧ a ∈ domain ∧
      ∀ va ∈ domain, Nonempty (StepData v src ws k.1 ⟨k.2.2⟩ domain va))) := do
  let some (t,a) := k.2.1[0]? | throw "missing mapped version demand"
  let ⟨one⟩ ← fact (k.2.1 = #[(t,a)]) "duplicate version table"
  let entries ← MappedRequirements.readDemandChain v src k.1 ⟨k.2.2⟩ a
  let domain := entries.map (·.address)
  let ⟨start⟩ ← fact (a ∈ domain) "runtime start outside supplied geometry"
  let ⟨steps⟩ ← allFacts (step src ws v k.1 ⟨k.2.2⟩ domain) domain
  return ⟨t,a,domain,one,start,steps⟩

def qualify (src : ByteArray) (ws : Words) (s : PathNameSource) :
    Except String (PLift (SourceFrame src ws s)) := do
  let ⟨ss⟩ ← allFacts (entry src ws s.view) s.view.sections.zipIdx.toList
  let ⟨rs⟩ ← allFacts (fun (world : Nat × List RoleKey) => allFacts (roleResource src ws s.view) world.2) (keys s)
  return ⟨⟨fun p hp => ss p (Array.mem_toList_iff.mpr hp),rs⟩⟩
end VersionSupport
#print axioms VersionSupport.qualify
