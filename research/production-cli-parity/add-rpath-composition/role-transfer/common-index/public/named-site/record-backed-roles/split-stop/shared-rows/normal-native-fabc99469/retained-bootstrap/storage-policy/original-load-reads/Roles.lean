import ScalarRoutes
import PrefixPages
open Patchelf Elf ClassView StoredNeeded PoolAppend BootstrapPrefix
namespace EarlierRoot
abbrev used := [Slot.flags,.offset,.address,.fileSize,.memorySize]
def EqualUsed (a b : Row) := ∀ k ∈ used,a k=b k
private theorem projections (a b : Row) (h : EqualUsed a b) :
    a .flags=b .flags ∧ live a=live b ∧ mainCell pt a=mainCell pt b ∧
      ∀ g∈Pages, con g a=con g b ∧ activePages false g a=activePages false g b ∧ activePages true g a=activePages true g b := by
  have of := h .offset (by decide)
  have va := h .address (by decide)
  have fs := h .fileSize (by decide)
  have ms := h .memorySize (by decide)
  have fl := h .flags (by decide)
  have basic (g) : loadPages g a=loadPages g b := by simp only [loadPages,of,va,fs,ms,fl]
  have act (o g) : activePages o g a=activePages o g b := by simp only [activePages,basic,va,fs,ms,fl]
  exact ⟨fl,by simp only [live,fs,ms], by simp only [mainCell,of,va,fs],
    fun g _ => ⟨by simp only [con,of,va],act false g,act true g⟩⟩

def expanded (r : Row) (start : Nat) := prefixField r start (r .address-(r .offset-start)) (r .offset-start)
def ValidPrefix (pt : Span) (r : Row) (start : Nat) :=
  start ≤ r .offset ∧ r .offset-start ≤ r .address ∧ 0<r .fileSize ∧
  (pt.pos<start ∨ r .offset≤pt.pos) ∧ ∀ g∈Pages, start/g=r .offset/g ∧ (r .address-(r .offset-start))/g=r .address/g

private theorem prefix_effect (a : Row) (start : Nat) (h : ValidPrefix pt a start) :
    a .flags=expanded a start .flags ∧ live a=live (expanded a start) ∧ mainCell pt a=mainCell pt (expanded a start) ∧
    ∀ g∈Pages, con g a=con g (expanded a start) ∧
      activePages false g a=activePages false g (expanded a start) ∧ activePages true g a=activePages true g (expanded a start) := by
  obtain ⟨lo,va,nz,head,page⟩ := h
  refine ⟨rfl,?_,?_,?_⟩
  · have nz1 : (a .fileSize != 0)=true := bne_iff_ne.mpr (Nat.ne_of_gt nz)
    have nz2 : (a .fileSize+(a .offset-start) != 0)=true := bne_iff_ne.mpr (by omega)
    simp only [live,expanded,prefixField,nz1,nz2,Bool.true_or]
  · simp only [mainCell,expanded,prefixField,Bool.and_eq_true,decide_eq_true_eq]
    split <;> split <;> first | rfl | congr 1 <;> omega | exfalso; omega
  · intro g hg
    obtain ⟨f,v⟩ := page g hg
    have cc := prefix_congruence a start g lo va f v
    exact ⟨by apply Bool.eq_iff_iff.mpr;simpa only [con,beq_iff_eq] using cc.symm,
      (prefix_pages a start g false va nz f v).2.symm,(prefix_pages a start g true va nz f v).2.symm⟩

def Roles (pt : Span) (chosen : Bool) (start : Nat) (a b : Row) :=
  a .kind=b .kind ∧ (a .kind=6 → a .address=b .address) ∧ (a .kind=1 →
    if chosen then ValidPrefix pt a start ∧ EqualUsed (expanded a start) b else EqualUsed a b)

theorem role_effect (h : Roles pt chosen start a b) : Effect pt a b := by
  obtain ⟨kind,phdr,load⟩ := h
  refine ⟨by rw [kind],?_,?_⟩
  · unfold phdrCell;rw [←kind];split <;> simp_all
  · intro k
    specialize load (beq_iff_eq.mp k)
    cases chosen
    · exact projections a b load
    · obtain ⟨g,fields⟩ := load
      obtain ⟨f,e,m,p⟩ := prefix_effect a start g
      obtain ⟨u,v,n,q⟩ := projections (pt:=pt) (expanded a start) b fields
      exact ⟨f.trans u,e.trans v,m.trans n,fun z h => ⟨((p z h).1).trans (q z h).1,
        ((p z h).2.1).trans (q z h).2.1,((p z h).2.2).trans (q z h).2.2⟩⟩
end EarlierRoot
