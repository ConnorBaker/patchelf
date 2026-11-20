import DemandSupport
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace VersionSupport
private def fact (P : Prop) [Decidable P] (why : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why
private def license (b : ByteArray) (ws : Words) (ss : List Span) := fact (Licensed b ws ss) "unlicensed original version read"
private def allFacts {P : α → Prop} (get : (x : α) → Except String (PLift (P x))) :
    (xs : List α) → Except String (PLift (∀ x ∈ xs, P x))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let ⟨a⟩ ← get x
    let ⟨b⟩ ← allFacts get xs
    return ⟨by simpa only [List.forall_mem_cons] using And.intro a b⟩

def wordResource (src : ByteArray) (ws : Words) (f : Format) (s w : Span) (st : StringTable) :
    Except String (PLift (WordResource src ws f s w st)) := do
  let ⟨n⟩ ← license src ws [w]
  let ⟨(r,rs),old⟩ ← marked ((requirement f s ⟨true,w,st,st⟩).run src)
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

def addresses (src : ByteArray) (v : View) : Except String (List Nat) := do
  let mut addrs := []
  for (s,i) in v.sections.zipIdx do
    if s.kind == 0x6ffffffe then
      let (words,_) ← (versions v.format s.file s.file.pos (v.format.field src v.format.sectionTable (v.shBase i) .info)).run src
      addrs := addrs ++ words.map (fun w => s.addr + (w.pos-s.file.pos-4))
  return addrs

def step (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (st : StringTable) (domain : List Nat) (va : Nat) :
    Except String (PLift (Nonempty (StepData v src ws ls st domain va))) := do
  let ⟨h,read⟩ ← marked (v.runtimeOrigin (some ls) src va 16)
  let ⟨name⟩ ← license src ws [⟨h.pos+4,4⟩]
  let ⟨link⟩ ← license src ws [⟨h.pos+12,4⟩]
  let ⟨(r,rs),original⟩ ← marked ((requirement v.format ⟨h.pos,src.size-h.pos⟩ ⟨true,⟨h.pos+4,4⟩,st,st⟩).run src)
  let ⟨aux⟩ ← license src ws rs
  let n := v.format.read src (h.pos+12) 4
  let ⟨next⟩ ← fact (n ≠ 0 → va+n ∈ domain) "next mapped record absent"
  return ⟨⟨⟨h,read,name,link,⟨r,rs,original,aux⟩,next⟩⟩⟩

def roleResource (src : ByteArray) (ws : Words) (v : View) (domain : List Nat) (k : RoleKey) :
    Except String (PLift (∃ t a, k.2.1 = #[(t,a)] ∧ a ∈ domain ∧
      ∀ va ∈ domain, Nonempty (StepData v src ws k.1 ⟨k.2.2⟩ domain va))) := do
  let some (t,a) := k.2.1[0]? | throw "missing mapped version demand"
  let ⟨one⟩ ← fact (k.2.1 = #[(t,a)]) "duplicate version table"
  let ⟨start⟩ ← fact (a ∈ domain) "runtime start outside supplied geometry"
  let ⟨steps⟩ ← allFacts (step src ws v k.1 ⟨k.2.2⟩ domain) domain
  return ⟨t,a,one,start,steps⟩

def qualify (src : ByteArray) (ws : Words) (s : PathNameSource) :
    Except String {domain : List Nat // SourceFrame src ws s domain} := do
  let domain ← addresses src s.view
  let ⟨ss⟩ ← allFacts (entry src ws s.view) s.view.sections.zipIdx.toList
  let ⟨rs⟩ ← allFacts (fun (world : Nat × List RoleKey) => allFacts (roleResource src ws s.view domain) world.2) (keys s)
  return ⟨domain,⟨fun p hp => ss p (Array.mem_toList_iff.mpr hp),rs⟩⟩
end VersionSupport
#print axioms VersionSupport.qualify
