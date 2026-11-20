import RolePool
import SlotName
open Patchelf.Elf ClassView MappedRequirements
open Patchelf.Research.FreshPath
namespace VersionSupport.PoolRecords

structure Slot where
  start : Nat
  stop : Nat
  text : ByteArray

def Slot.fits (s : Slot) (pool : StringTable) :=
  s.start ≤ s.stop ∧ s.stop < pool.bytes.size ∧ s.text.size ≤ s.stop-s.start

def Slot.pool (s : Slot) (old : StringTable) : StringTable :=
  ⟨rewritePathRange old.bytes s.start s.stop s.text⟩

/-- The given source role elects the offsets and their string-pool bytes. -/
def Slot.nameOK (s : Slot) (a : Image) (va field : Nat) : Bool :=
  match a.read va 16 with
  | .error _ => false
  | .ok raw =>
    let index := a.view.format.read raw field 4
    match a.pool.lookup index with
    | none => false
    | some name => decide (NameAgreement a.pool.bytes s.text s.start s.stop index name)

theorem Slot.name_ok (s : Slot) (a b : Image) (fits : s.fits a.pool)
    (pool : b.pool = s.pool a.pool) (pass : s.nameOK a va field = true) : NamesAt a b va field := by
  intro raw got name read
  simp only [Slot.nameOK,got,read,decide_eq_true_eq] at pass
  rw [pool]
  exact rewrite_keeps_name read fits.1 fits.2.1 fits.2.2 pass

def Slot.namesOK (s : Slot) (a : Image) (entries : List DemandEntry) : Bool :=
  entries.all fun e => s.nameOK a e.address 4 && e.reads.tail.all (fun span => s.nameOK a span.pos 8)

theorem Slot.role (s : Slot) (a b : Image) (r t : PathNameRole)
    (left : a = image a.view a.bytes r a.base) (right : b = image b.view b.bytes t b.base)
    (sourceRoot : Root r a.base) (targetRoot : Root t b.base) (fmt : b.view.format = a.view.format)
    (size : a.bytes.size ≤ b.bytes.size)
    (seen : readDemandChain a.view a.bytes a.pages a.pool a.base = .ok es)
    (fits : s.fits a.pool) (pass : s.namesOK a es = true) (pool : b.pool = s.pool a.pool)
    (records : ∀ e ∈ es, ∀ span ∈ e.reads, Backed a b span) :
    PathVersionNeeds.role b.bytes b.view t = PathVersionNeeds.role a.bytes a.view r := by
  apply role_ok a b r t left right sourceRoot targetRoot fmt size seen
  intro entry mem
  have all := List.all_eq_true.mp pass entry mem
  simp only [Bool.and_eq_true] at all
  obtain ⟨head,aux⟩ := all
  exact ⟨records entry mem,s.name_ok a b fits pool head,
    fun span hit => s.name_ok a b fits pool (List.all_eq_true.mp aux span hit)⟩
end VersionSupport.PoolRecords
#print axioms VersionSupport.PoolRecords.Slot.role
