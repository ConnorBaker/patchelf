import StaticSourceSites
import SourceContextWindows
namespace ElfDenotation.TypedGapInsertion.StaticSites
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SectionVersions
open NameOnly.RuntimeCore SharedDocument ContextReads
theorem window_sites (src : Buffer) (before : DirectBoundary.Boundary src) (w : ProgramSchedule src.size)
    (x : StaticFacts) {bind poolIndex : Nat} (s : Inputs src before w placed bind poolIndex d p root pool x)
    (after : DirectBoundary.Boundary (w.emit src))
    (table : Table (w.emit src) before.image.order before.image.header)
    (win : WindowResults src (w.emit src) before root watch wr gr name got ps table)
    (rows : table.rows = placed) (tableNames : table.names = before.image.sections.names)
    (orderEq : after.image.order = before.image.order)
    (sections : after.image.sections.rows = placed) (names : after.image.sections.names = before.image.sections.names)
    (binding : after.image.layout.binding.index = bind) (poolLink : field after.image.layout.sectionRow .link = poolIndex)
    (rootVal : after.image.layout.program.address.val = d.address)
    (rootSec : field after.image.layout.sectionRow .address = d.address)
    (poolAdr : after.image.dynamic.pool.address = p.address) (poolPos : after.image.dynamic.pool.offset = p.offset)
    (poolLen : after.image.dynamic.pool.size = p.size) :
    ∃ sym ss poolSym, PathWindowEdit.qualifiedSites (w.emit src) after = .ok (sym,got,ss) ∧
      PathWindowEdit.poolSectionSite (w.emit src) after = .ok poolSym := by
  have choose := win.gotSelected
  rw [rows,tableNames] at choose
  have same : (x.got,x.gotName) = (gr,name) := List.cons.inj (s.gotRow.symm.trans choose) |>.1
  have off : field x.got .offset = got := (congrArg (fun p => field p.1 .offset) same).trans win.gotOff
  obtain ⟨_,raw,_,reads,word,_⟩ := win.gotReads
  have result := sites src before w x s after orderEq sections names binding poolLink rootVal rootSec
    poolAdr poolPos poolLen (off ▸ reads) word
  exact ⟨_,_,_,off ▸ result⟩
end ElfDenotation.TypedGapInsertion.StaticSites
