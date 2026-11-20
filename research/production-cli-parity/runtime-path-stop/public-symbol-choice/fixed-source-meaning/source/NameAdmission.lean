import CollectNames
import NameWalkStrong
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.Soname NameWalk

abbrev CountsFrame (v : View) (src : ByteArray) (ws : Words) :=
  (layers : List LoadPages) → (old : Array (Nat × Nat)) → Except String (PLift
    (v.runtimeNameCounts64 (emit src ws) layers (old.filter (fun r => r.1 != 15 && r.1 != 29)) =
     v.runtimeNameCounts64 src layers old))

def namesAt (w : InputWorld v src layers ws origin) (f : Format) (addr n : Nat) : Except String (PLift
    (Both Eq (tableNames f v src layers addr n w.oldPool)
      (tableNames f v (emit src ws) layers addr n w.newPool))) := do
  let pair ← namePair w f addr n
  return ⟨⟨pair.names,pair.names,by
    simp only [tableNames,pair.oldRead,bind,Except.bind,pair.oldNames],by
    simp only [tableNames,pair.newRead,bind,Except.bind,pair.newNames],rfl⟩⟩

def activeRole (w : InputWorld v src layers ws origin) (countsFrame : CountsFrame v src ws) :
    Except String (ActiveRole v.format v src (emit src ws) layers w.old w.fresh w.oldPool w.newPool) := do
  let ⟨a,first⟩ ← marked (dynamicValue w.old 6 "ambiguous runtime symbols" "missing runtime symbols")
  let ⟨b,second⟩ ← marked (dynamicValue w.fresh 6 "ambiguous runtime symbols" "missing runtime symbols")
  let ⟨same⟩ ← demand (b = a) "changed symbol-table address"
  let ⟨counts,found⟩ ← marked (v.runtimeNameCounts64 src layers w.old)
  let ⟨future⟩ ← countsFrame layers w.old
  let stride := fun r => dynamicValue r 11 "ambiguous runtime symbol stride" "missing runtime symbol stride"
  let stridePair ← (do
    if h : (bounds counts).any (fun n => n.any (· > 0)) then
      let ⟨i,hi⟩ ← marked (stride w.old)
      let ⟨j,hj⟩ ← marked (stride w.fresh)
      let ⟨eq⟩ ← demand (i = v.format.symbol.size ∧ j = v.format.symbol.size) "wrong symbol stride"
      return PLift.up (fun _ => And.intro (hi.trans (congrArg Except.ok eq.1)) (hj.trans (congrArg Except.ok eq.2)))
    else return PLift.up (fun yes => False.elim (h yes)) :
    Except String (PLift ((bounds counts).any (fun n => n.any (· > 0)) = true →
      stride w.old = .ok v.format.symbol.size ∧ stride w.fresh = .ok v.format.symbol.size)))
  let ss := v.sections.filter (fun s => s.kind == 11 && s.addr == a)
  let ⟨sections⟩ ← collect (fun (s : Section) => namesAt w v.format a s.file.len) ss.toList
  let ⟨all⟩ ← collect (fun n => namesAt w v.format a (n*v.format.symbol.size)) (bounds counts).reduceOption
  return ⟨a,counts,first,second.trans (congrArg Except.ok same),found,by rw [w.ordered]; exact future.trans found,
    stridePair.down,fun s hs => sections s (by simpa [ss] using hs),
    fun n hn => all n (by simpa [List.reduceOption] using hn)⟩

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def rolePairText (v : View) (src : ByteArray) (ws : Words) (counts : CountsFrame v src ws)
    (layers : List LoadPages) (origin : Nat) :
    Except String (PLift (∃ r : NameWalk.RolePair v.format v src (emit src ws) layers origin,
      ∀ u t, pathRoleStrings r.poolA r.rowsA = .ok u → pathRoleStrings r.poolB r.rowsB = .ok t →
        u.withoutPaths = t)) := do
  let w ← inputWorld v src ws layers origin
  let has := fun (rows : NameWalk.Rs) => rows.any (fun r => r.1 == 6)
  let ⟨same⟩ ← demand (has w.old = has w.fresh) "changed symbol tag presence"
  let required ← (do
    if h : has w.old then
      let live ← activeRole w counts
      return PLift.up (fun _ => Nonempty.intro live)
    else return PLift.up (fun yes => False.elim (h yes)) :
    Except String (PLift (has w.old = true → Nonempty (ActiveRole v.format v src (emit src ws)
      layers w.old w.fresh w.oldPool w.newPool))))
  let ⟨equal⟩ ← demand ((w.sourceStrings.withoutPaths == w.freshStrings) = true) "retained runtime path strings changed"
  let r : NameWalk.RolePair v.format v src (emit src ws) layers origin := ⟨w.old,w.fresh,w.extent.pos,w.extent.pos,w.source,w.output,by simp [w.sourceExtent],
    by simp [w.outputExtent],w.oldPool,w.newPool,⟨_,w.oldRead⟩,⟨_,w.newRead⟩,
    ⟨_,w.oldRefs⟩,⟨_,w.newRefs⟩,same,required.down⟩
  return ⟨r,fun u t source target => by
    have first := Except.ok.inj (w.oldRefs.symm.trans source)
    have second := Except.ok.inj (w.newRefs.symm.trans target)
    rw [←first,←second]; exact eq_of_beq equal⟩

end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.rolePairText
