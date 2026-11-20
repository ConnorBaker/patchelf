import TableInputs
open Patchelf.Elf
namespace Patchelf.Research.TablePlacement

private def getSome (x : Option α) (msg : String) : Except String {a // x = some a} :=
  match x with | some a => .ok ⟨a,rfl⟩ | none => .error msg
private def fact (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg
private def singleton (xs : Array α) : Except String {p // xs = #[p]} := do
  let ⟨x,first⟩ ← getSome xs[0]? "missing unique program"
  let ⟨n⟩ ← fact (xs.size = 1) "ambiguous program"
  return ⟨x,by
    apply Array.ext (by simpa using n)
    intro i hi _
    have : i = 0 := by omega
    subst i
    simpa using (getElem?_eq_some_iff.mp first).2⟩

private def listAll (P : α → Prop) (check : (x : α) → Except String (PLift (P x))) :
    (xs : List α) → Except String (PLift (∀ x ∈ xs, P x))
  | [] => pure ⟨by simp⟩
  | x::xs => do
    let ⟨a⟩ ← check x
    let ⟨b⟩ ← listAll P check xs
    return ⟨fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ a) (b y)⟩
private def allIn (xs : Array α) (P : α → Prop) (check : (x : α) → Except String (PLift (P x))) :
    Except String (PLift (∀ x ∈ xs, P x)) := do
  let ⟨p⟩ ← listAll P check xs.toList
  return ⟨fun x hx => p x (by simpa using hx)⟩

def capture (page : Option Nat) (e edited : ElfFile) : Except String (TableResources page e edited) := do
  let ⟨ph,elected⟩ ← singleton (e.phdrs.filter (·.type == Layout.PhType.PT_PHDR))
  let ⟨table⟩ ← fact ((ph.offset != e.header.phoff || ph.filesz.val != e.phdrs.size*Layout.phdrSize ||
    ph.memsz != ph.filesz || ph.paddr.val != ph.vaddr.val) = false) "PHDR origin"
  let b : Bounds e := ⟨ph,elected,table⟩
  let ⟨load⟩ ← fact (e.phdrs.any b.load = true) "readable LOAD backing"
  let ⟨interpreters⟩ ← allIn e.sections.zipIdx (fun a => b.section a.1 = true → (some a.2 == e.interpIdx) = true →
    ∃ ip, e.phdrs.filter (·.type == Layout.PhType.PT_INTERP) = #[ip] ∧ (ip.offset == a.1.offset &&
        ip.vaddr == a.1.addr && ip.filesz.val == a.1.encodedSize && ip.paddr.val == ip.vaddr.val) = true)
    (fun a => do
      if x : b.section a.1 = true then
        if y : (some a.2 == e.interpIdx) = true then
          let ⟨ip,idx⟩ ← singleton (e.phdrs.filter (·.type == Layout.PhType.PT_INTERP))
          let ⟨ok⟩ ← fact ((ip.offset == a.1.offset && ip.vaddr == a.1.addr && ip.filesz.val == a.1.encodedSize &&
            ip.paddr.val == ip.vaddr.val) = true) "unbound interpreter"
          return ⟨fun _ _ => ⟨ip,idx,ok⟩⟩
        else return ⟨fun _ h => False.elim (y h)⟩
      else return ⟨fun h => False.elim (x h)⟩)
  let ⟨other⟩ ← fact (∀ a ∈ e.sections.zipIdx, b.section a.1 = true → (some a.2 == e.interpIdx) = false →
    (a.1.type == Layout.ShType.SHT_NOTE && b.notes.any (owns · a.1)) = true) "unsupported section"
  let ⟨owners⟩ ← fact (∀ a ∈ e.sections.zipIdx, b.section a.1 = true → ∀ p ∈ e.phdrs,
    overlap p a.1 = true → b.allowed a.1 a.2 p = true) "additional program owner"
  let grown := b.grown page edited
  let ⟨extra⟩ ← fact (grown.phdrs.size = e.phdrs.size+1) "expected new LOAD"
  let ⟨fixed⟩ ← allIn e.sections.zipIdx (fun a => ((b.growth edited)[a.2]?.getD false) = false →
    ∃ s, grown.sections[a.2]? = some s ∧ (s.offset == a.1.offset && s.addr == a.1.addr) = true)
    (fun a => do
      if h : ((b.growth edited)[a.2]?.getD false) = false then
        let ⟨s,src⟩ ← getSome grown.sections[a.2]? "missing section"
        let ⟨eq⟩ ← fact ((s.offset == a.1.offset && s.addr == a.1.addr) = true) "unexpected move"
        return ⟨fun _ => ⟨s,src,eq⟩⟩
      else return ⟨fun v => False.elim (h v)⟩)
  let ⟨notes⟩ ← allIn (b.rows page edited) (fun p => b.skip edited p = false →
    ∃ a first, firstNote e p = some a ∧ grown.sections[a.2]? = some first ∧
      ∀ x ∈ e.sections.zipIdx, owns p x.1 = true → ∃ s, grown.sections[x.2]? = some s ∧
        (first.offset.val+(x.1.offset.val-p.offset.val) != s.offset.val ||
         first.addr.val+(x.1.offset.val-p.offset.val) != s.addr.val) = false) (fun p => do
      if h : b.skip edited p = false then
        let ⟨a,idx⟩ ← getSome (firstNote e p) "missing NOTE start"
        let ⟨first,old⟩ ← getSome grown.sections[a.2]? "missing new NOTE"
        let ⟨within⟩ ← allIn e.sections.zipIdx _ (fun x => do
          if yes : owns p x.1 = true then
            let ⟨s,sc⟩ ← getSome grown.sections[x.2]? "missing NOTE member"
            let ⟨eq⟩ ← fact ((first.offset.val + (x.1.offset.val-p.offset.val) != s.offset.val ||
              first.addr.val + (x.1.offset.val-p.offset.val) != s.addr.val) = false) "NOTE geometry"
            return ⟨fun _ => ⟨s,sc,eq⟩⟩
          else return ⟨fun v => False.elim (yes v)⟩)
        return ⟨fun _ => ⟨a,first,idx,old,within⟩⟩
      else return ⟨fun v => False.elim (h v)⟩)
  return ⟨b,load,interpreters,other,owners,extra,fixed,notes⟩
