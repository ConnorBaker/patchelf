import OrderedPools
import AssignCapture
import CompactNeed
open Patchelf.Elf Reader ClassView StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases

def originalRow (src : ByteArray) (base i : Nat) :=
  src.extract (base+i*64) (base+(i+1)*64)

structure NeedSource (e : ElfFile) (src : ByteArray) (base n : Nat) : Prop where
  roots : ∀ i, i < e.sections.size → i ≠ n →
    let row := originalRow src base i
    readU32 row 4 = 0x6ffffffe →
      (readU64 row 8 &&& 0x40 = 0 ∨ (readU32 row 44).toNat < n) ∧ (readU32 row 40).toNat ≠ n

theorem survivorReads (a : Ready src e) (g : SectionOrigins a) (req : NeedSource e src a.g.sh a.n)
    (i : Nat) (hi : i < e.sections.size) (kept : i ≠ a.n) :
    let j := rankOf a.n i
    let old := a.old.sections[i]'(g.oldCount ▸ hi)
    let new := a.v.sections[j]'(g.newCount ▸ rank_inside g.removed hi kept)
    rowSummary new = rowSummary old ∧ (old.kind = 0x6ffffffe →
      new.link = rankOf a.n old.link ∧ old.link ≠ a.n ∧
      Projection.field src a.x.val a.v.format a.v.format.sectionTable (a.v.shBase j) .info =
        a.old.format.field src a.old.format.sectionTable (a.old.shBase i) .info) := by
  intro j s t
  have io : a.old.shBase i = a.g.sh+i*64 := by rw [View.shBase,g.oldOrigin,g.oldFmt]; rfl
  have jo : a.v.shBase j = a.g.sh+j*64 := by rw [View.shBase,g.newOrigin,g.newFmt]; rfl
  have fit := g.inside
  have hj := rank_inside g.removed hi kept
  let row := originalRow src a.g.sh i
  have len : row.size = 64 := by simp only [row,originalRow,ByteArray.size_extract]; omega
  have oldRaw : (rowSupport a.old i).bytes src = row := by
    simp only [rowSupport,Span.bytes,io,row,originalRow,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  obtain ⟨ok,b,done,_,mem⟩ := assignments_capture src e a.n a.g a.x i hi kept fit a.words
  have newRaw : (rowSupport a.v j).bytes (emit src a.x.val) = b := by
    rw [rowSupport,jo]; exact emit_word a.valid mem
  have opened := (Projection.view_eq a.enough a.valid).trans a.model
  obtain ⟨os,ol,oc⟩ := readRowFields src a.old a.source g.oldFmt i (g.oldCount ▸ hi) (by rw [io]; omega)
  obtain ⟨ns,nl,nc⟩ := readRowFields _ a.v opened g.newFmt j (g.newCount ▸ hj) (by rw [jo,emit_size]; omega)
  rw [oldRaw] at os ol oc
  rw [newRaw] at ns nl nc
  have fr := compactRow_frame e src row a.n (a.g.sh+j*64) (by omega) ok b done
  have both : rawSummary b = rawSummary row := by
    unfold rawSummary
    rw [fr.2 4 (by omega) (by decide),fr.read64 (p:=24) (by omega) (by decide),
      fr.read64 (p:=32) (by omega) (by decide)]
  refine ⟨ns.trans (both.trans os.symm),?_⟩
  intro hit
  have rawKind : readU32 row 4 = 0x6ffffffe := UInt32.toNat_inj.mp ((congrArg Prod.fst os).symm.trans hit)
  obtain ⟨count,other⟩ := req.roots i hi kept rawKind
  obtain ⟨out,q,_,info,link⟩ := compactRow_verneed e src row a.n (a.g.sh+j*64)
    (by omega) rawKind ((countCoherent_iff e row a.n (Nat.zero_lt_of_ne_zero a.nonzero) g.removed).mpr count) other
  change compactRow e src row a.n (a.g.sh+j*64) = .ok (ok,b) at done
  rw [q] at done
  cases done
  refine ⟨nl.trans (link.trans (congrArg (rankOf a.n) ol.symm)),ol ▸ other,?_⟩
  rw [← Projection.field_eq a.valid]
  exact nc.trans ((congrArg UInt32.toNat info).trans oc.symm)

end Patchelf.Elf.ResolutionCache.Phases
