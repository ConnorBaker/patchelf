import Patchelf.Elf.NeededSpelling
open Patchelf.Elf
namespace FunctorTrial

structure Request (α : Type) where
  provider : α
  names : StoredNeeded.Names
  hash : Nat
  hidden : Bool

instance : Functor Request where
  map f r := ⟨f r.provider,r.names,r.hash,r.hidden⟩
instance : LawfulFunctor Request where
  map_const := rfl
  id_map _ := rfl
  comp_map _ _ _ := rfl

inductive Binding (α : Type) where
  | exact (raw : Nat) (selected : Option (Request α))
  | imported (selected : Request α)
instance : Functor Binding where
  map f
    | .exact n r => .exact n (r.map (Functor.map f))
    | .imported r => .imported (Functor.map f r)
instance : LawfulFunctor Binding where
  map_const := rfl
  id_map b := by cases b with
    | imported r => rfl
    | exact n r => cases r <;> rfl
  comp_map f g b := by cases b with
    | imported r => rfl
    | exact n r => cases r <;> rfl

def Request.ofActual (r : VersionReference.Request) : Request ByteArray :=
  ⟨r.provider,r.names,r.hash,r.hidden⟩
def Request.toActual (r : Request ByteArray) : VersionReference.Request :=
  ⟨r.provider,r.names,r.hash,r.hidden⟩
def Binding.ofActual : VersionReference.Binding → Binding ByteArray
  | .exact n r => .exact n (r.map Request.ofActual)
  | .imported r => .imported (Request.ofActual r)
def Binding.toActual : Binding ByteArray → VersionReference.Binding
  | .exact n r => .exact n (r.map Request.toActual)
  | .imported r => .imported (Request.toActual r)

theorem request_map (f : ByteArray → ByteArray) (r : VersionReference.Request) :
    Request.toActual (f <$> Request.ofActual r) = VersionReference.Request.rename f r := rfl

theorem binding_map (f : ByteArray → ByteArray) (b : VersionReference.Binding) :
    Binding.toActual (f <$> Binding.ofActual b) = VersionReference.Binding.rename f b := by
  cases b with
  | imported r => rfl
  | exact n r => cases r <;> rfl

inductive NameField (α : Type) where
  | fixed (bytes : ByteArray)
  | subject (value : α)
instance : Functor NameField where
  map f
    | .fixed b => .fixed b
    | .subject a => .subject (f a)
instance : LawfulFunctor NameField where
  map_const := rfl
  id_map a := by cases a <;> rfl
  comp_map _ _ a := by cases a <;> rfl

def classify (r : Nat × ByteArray) : Nat × NameField ByteArray :=
  (r.1,if r.1 == 1 then .subject r.2 else .fixed r.2)
def decode (r : Nat × NameField ByteArray) : Nat × ByteArray :=
  (r.1,match r.2 with | .fixed b => b | .subject b => b)
def mapTagged (f : ByteArray → ByteArray) (r : Nat × ByteArray) :=
  let (tag,name) := classify r
  decode (tag,f <$> name)

theorem tagged_map (f : ByteArray → ByteArray) (r : Nat × ByteArray) :
    mapTagged f r = MappedRequirements.renameTagged f r := by
  rcases r with ⟨tag,name⟩
  by_cases h : tag == 1 <;> simp [mapTagged,classify,decode,MappedRequirements.renameTagged,h,Functor.map]

def candidateRename (s : MappedRequirements.Observation) (f : ByteArray → ByteArray) : MappedRequirements.Observation :=
  {s with
    names := s.names.map (Array.map (mapTagged f))
    requirements := s.requirements.map (List.map (Prod.map f id))
    bindings := s.bindings.map (Option.map (List.map fun b => Binding.toActual (f <$> Binding.ofActual b)))}

theorem rename_exact (s : MappedRequirements.Observation) (f : ByteArray → ByteArray) :
    candidateRename s f = s.rename f := by
  have tags : mapTagged f = MappedRequirements.renameTagged f := funext (tagged_map f)
  simp only [candidateRename,MappedRequirements.Observation.rename,tags,binding_map]

def candidateMeaning (s : MappedRequirements.Source) (pairs : List StoredNeeded.Names) :=
  candidateRename s.observe (StoredNeeded.rename pairs)
theorem meaning_exact (s : MappedRequirements.Source) (pairs : List StoredNeeded.Names) :
    candidateMeaning s pairs = s.meaning pairs := rename_exact ..

def candidateCheck (source : Option MappedRequirements.Source) (dst : ByteArray)
    (pairs : List StoredNeeded.Names) : Except String Unit := do
  let some before := source | return
  let some after ← MappedRequirements.elect dst | throw "missing target i386 roles"
  ClassView.need (candidateMeaning before pairs == after.observe) "mapped dependency or GNU version meaning changed"

theorem check_exact (source : Option MappedRequirements.Source) (dst : ByteArray)
    (pairs : List StoredNeeded.Names) :
    candidateCheck source dst pairs = MappedRequirements.checkElected source dst pairs := by
  cases source <;> simp only [candidateCheck,MappedRequirements.checkElected,meaning_exact]
  all_goals rfl

#print axioms binding_map
#print axioms tagged_map
#print axioms meaning_exact
#print axioms check_exact
end FunctorTrial
