import FileRealization
import Roster
import NeededGeometry
import Editor.ResolutionCache
import Editor.Window
open Editor Header Dynamic Acquisition FileReading
open private Image Image.versionExtents VersionExtent VersionExtent.size VersionExtent.origin VersionExtent.label VersionOrigin VersionOrigin.file VersionOrigin.zero VersionOrigin.fault versionBytes from Editor.Dynamic

open private Image Image.mk Image.ss Image.ps Image.pool Image.strtab Image.dynamic Image.metadata Image.active
  Image.references Image.operands Image.operandQuery Image.dynamicObjects Image.objectValues Image.has Image.value
  geometryLoad geometryOwners geometryQuery imageAt image Row Row.tag Row.value Row.operand rowsAt unique
  VersionGoal VersionChoice VersionChoice.mk VersionChoice.out versionOriginal versionAccepts checkedVersion versionPath
  VersionRule Reference readings keepDynamicObjects windows retainIndices place expected held hasProgram
  from Editor.Dynamic
open private oneDirectory from NeededGeometry

namespace VersionPivot
theorem layout_eq (v : Image) (a b : View) (qs : List Nat) (sz : a.size = b.size) (head : a.read 0 6 = b.read 0 6) :
    Image.versionExtents v a qs = Image.versionExtents v b qs := by simp only [Image.versionExtents,sz,head]

theorem values_eq (w : VersionExtent) (a b : View)
    (h : ∀ i < VersionExtent.size w, ∀ p, VersionExtent.origin w i = VersionOrigin.file p → a.read p (p+1) = b.read p (p+1)) :
    versionBytes a w = versionBytes b w := by
  unfold versionBytes
  dsimp only
  congr 2
  simp only [forIn, Std.Legacy.Range.forIn'_eq_forIn'_range']
  apply List.forIn'_congr rfl rfl
  intro i hi s
  have bound : i < VersionExtent.size w := by simpa [Std.Legacy.Range.size,List.mem_range'_1] using hi
  cases e : VersionExtent.origin w i with
  | file p => simp only [h i bound p e]
  | zero | fault => rfl

private def inBounds (b : ByteArray) (ws : Writes) :=
  ws.all fun (p,raw) => p+raw.size ≤ b.size && directoryFree b p raw.size

private theorem frame {src : ByteArray} {ws : Writes} (safe : inBounds src ws = true) :
    let out := emit src ws
    out.size = src.size ∧ readDirectory out = readDirectory src ∧ out.extract 0 64 = src.extract 0 64 := by
  induction ws generalizing src with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons w rest ih =>
    obtain ⟨p,raw⟩ := w
    have ⟨⟨bound,free⟩,others⟩ := (by simpa only [inBounds,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using safe :
      (p+raw.size ≤ src.size ∧ directoryFree src p raw.size = true) ∧ inBounds src rest = true)
    let b := raw.copySlice 0 src p raw.size
    have size : b.size = src.size := by simp [b,ByteArray.copySlice_eq_append,ByteArray.size_extract];omega
    obtain ⟨dir,head⟩ := oneDirectory src raw p bound free
    change readDirectory b = _ at dir
    change b.extract 0 64 = _ at head
    have safe' : inBounds b rest := by simpa only [inBounds,directoryFree,size,head] using others
    obtain ⟨sz,dirs,hd⟩ := ih safe'
    exact ⟨sz.trans size,dirs.trans dir,hd.trans head⟩

/-- Reconstruct the geometry from original owner and LOAD reads plus only the two mutable windows.
    The original metadata and extent stay fixed. -/
def shape? (src : ByteArray) (ws : Writes) :
    Option {im : Image // image (emit src ws) = .ok im} := do
  let ⟨safe⟩ ← verified (inBounds src ws = true)
  let ⟨tables,ht⟩ ← (witness (readDirectory src)).toOption
  let ⟨(f,d,s),ho⟩ ← (witness ((geometryOwners tables).run.run src)).toOption
  let forecast (a : Area) := (View.schedule src ws).area a
  let ⟨active,hr⟩ ← (witness (rowsAt f d.file (forecast d.file))).toOption
  let ⟨p,hp⟩ ← (witness (unique (active.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB")).toOption
  let ⟨l,hl⟩ ← (witness (unique (active.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ")).toOption
  let tail := geometryLoad tables ⟨0,f.headerSize⟩ d s p l
  let ⟨load,htail⟩ ← (witness (tail.run.run src)).toOption
  let ⟨own,ld⟩ ← verified (Fit.Local.permits (geometryOwners tables).run src ws ∧ Fit.Local.permits tail.run src ws)
  let out := emit src ws
  have g := NeededGeometry.fromStages ((Fit.Local.same _ _ _ own).trans ho)
    (by simpa only [forecast,View.schedule_eq,View.area_source] using hr) hp hl ((Fit.Local.same _ _ _ ld).trans htail)
  have hd := (frame safe).2.1.trans ht
  return ⟨Image.mk tables.2.2 tables.1.2 [⟨0,f.headerSize⟩,tables.1.1,tables.2.1] s load d p l active (forecast s.file), by
    simp only [image,imageAt,hd,g,bind,Except.bind,View.area_source,pure,Except.pure,forecast,View.schedule_eq]
    rfl⟩

private theorem shapes {b : ByteArray} {ws : Writes} (safe : inBounds b ws) (v : Image) (qs : List Nat) :
    Image.versionExtents v (emit b ws) qs = Image.versionExtents v b qs := by
  obtain ⟨size,_,head⟩ := frame safe
  apply layout_eq _ _ _ _ size
  have short := congrArg (fun x : ByteArray => x.extract 0 6) head
  simpa [ByteArray.extract_extract] using short

private def kept (src : ByteArray) (ws : Writes) (as : List Area) :=
  preserves src as ws && as.all (fun a => a.stop ≤ src.size)

private theorem retained {src ws as} (ok : kept src ws as = true) (a : Area) (h : a ∈ as) :
    a.bytes (emit src ws) = a.bytes src := by
  obtain ⟨permit,bound⟩ := Bool.and_eq_true_iff.mp ok
  exact OldStorage.emit_keeps _ _ _ _ permit h (of_decide_eq_true (List.all_eq_true.mp bound _ h))

private def fileAt (w : VersionExtent) (i : Nat) : Option Area :=
  match VersionExtent.origin w i with | VersionOrigin.file p => some ⟨p,1⟩ | _ => none

private def fileCells (w : VersionExtent) := (List.range (VersionExtent.size w)).filterMap (fileAt w)

private theorem framedValues {src : ByteArray} {ws : Writes} {regions : List VersionExtent} {keep : List Area}
    (safe : kept src ws (keep ++ regions.flatMap fileCells)) :
    regions.map (versionBytes (emit src ws)) = regions.map (versionBytes src) := by
  apply List.map_congr_left
  intro w hw
  apply values_eq
  intro i hi p hp
  apply retained safe ⟨p,1⟩
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨w,hw,List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,by simp [fileAt,hp]⟩⟩

private theorem honors {b ws raw qs} {keep : List Area} {g : Image} {regions}
    (bounded : inBounds b ws) (layout : Image.versionExtents g b qs = .ok regions)
    (equivalent : regions.map (versionBytes b) = raw)
    (license : kept b ws (keep ++ regions.flatMap fileCells)) :
    versionAccepts b (emit b ws) g keep (some (qs,raw)) := by
  simp [versionAccepts,shapes bounded,layout,Except.toOption,framedValues license,equivalent]
  exact fun a h => (retained license a (List.mem_append_left _ h)).symm

private theorem denies {b ws raw qs} {i : Nat} {keep : List Area} {g : Image} {regions r}
    (bounded : inBounds b ws) (layout : Image.versionExtents g b qs = .ok regions)
    (member : regions[i]? = some r)
    (diff : raw[i]? ≠ some (versionBytes (View.schedule b ws) r)) :
    ¬ versionAccepts b (emit b ws) g keep (some (qs,raw)) := by
  intro ok
  simp [versionAccepts,shapes bounded,layout,Except.toOption] at ok
  apply diff
  rw [←ok.1,List.getElem?_map,member,Option.map_some,View.schedule_eq]

private def foreign (g : Image) := Image.metadata g ++ (Image.ss g).toList.filterMap fun s =>
  if s.kind == 8 || s.kind == 6 then none else some s.file

private def apart (g : Image) (p : Nat) (raw : ByteArray) :=
  (foreign g).all fun a => max p a.pos ≥ min (p+raw.size) a.stop

private theorem permitsForeign {g p word} (safe : apart g p word) (b : ByteArray) :
    preserves b (foreign g) [(p,word)] := by
  simp only [preserves,List.all_cons,List.all_nil,Bool.and_true,List.all_eq_true]
  intro a h
  have free := List.all_eq_true.mp safe a h
  have yes : max p a.pos ≥ min (p+word.size) a.stop := of_decide_eq_true free
  apply Bool.or_eq_true_iff.mpr
  exact .inl (decide_eq_true yes)

private theorem pivot {src staged v refs keep pages old fresh regions f sec ptr final}
    (hd : image staged = .ok fresh) (hno : ¬versionAccepts src staged fresh keep (some (pages,old)))
    (hl : Image.versionExtents fresh staged pages = .ok regions)
    (hs : unique ((Image.ss fresh).toList.filter (·.kind == 0x6fffffff)) "ambiguous alternate version table" = .ok sec)
    (hp : unique ((Image.active fresh).filter (fun r => Row.tag r == 0x6ffffff0)) "ambiguous version operand" = .ok ptr)
    (hf : format src = f)
    (free : preserves staged (foreign fresh) [(Row.operand ptr,f.encode sec.va f.width)])
    (ho : image (emit staged [(Row.operand ptr,f.encode sec.va f.width)]) = .ok final)
    (paid : versionAccepts src (emit staged [(Row.operand ptr,f.encode sec.va f.width)]) final keep (some (pages,old))) :
    versionPath src staged v refs keep (some (pages,old)) =
      .ok (VersionChoice.mk _ final _ ho paid (.inl rfl)) := by
  subst f
  simp [foreign] at free
  set_option linter.unusedSimpArgs false in
  simp [versionPath,checkedVersion,witness_ok hd,hd,hno,hl,hs,hp,free,witness_ok ho,paid,
        bind,Except.bind,pure,Except.pure,require,OrElse.orElse]
  rfl

private theorem reframe {x y : ByteArray} (eq : x = y) {v refs keep before target fresh}
    {ax : image x = .ok fresh} {ay : image y = .ok fresh}
    {px : versionAccepts b x fresh keep target} {py : versionAccepts b y fresh keep target}
    {rule : VersionRule b v refs before target}
    {act : Except String (VersionChoice b v refs keep before)}
    (h : act = .ok (VersionChoice.mk x fresh target ax px rule)) :
    act = .ok (VersionChoice.mk y fresh target ay py rule) := by subst y; exact h

/-- These are the input-side guards that send bare SET through the unmarked, single existing RPATH branch. -/
structure Publication (src requested : ByteArray) where
  writes : Writes
  names : Names
  old : ByteArray
  elected : pathNames? src true = .ok (some names)
  oldName : (names.lookup 29 <|> names.lookup 15) = some old
  single : (names.filter (fun x => x.1 == 15 || x.1 == 29)).length = 1
  changed : old ≠ requested
  action : ResolutionCache.edit src (fun _ => pure (old != requested))
    (fun b => edit b (setSearchPath false requested) none false) = .ok (emit src writes)

private def bad? (b : ByteArray) (ws : Writes) (raw : _root_.List _) (rs : List VersionExtent) :
    Option {i : Fin rs.length // raw[i.val]? ≠ some (versionBytes (View.schedule b ws) rs[i])} :=
  (List.finRange rs.length).findSome? fun i =>
    if h : raw[i.val]? ≠ some (versionBytes (View.schedule b ws) rs[i]) then some ⟨i,h⟩ else none

set_option maxHeartbeats 800000 in
def fromOriginal? (b requested : ByteArray) : Option (Publication b requested) := do
  let ⟨some names,dispatch⟩ ← (witness (pathNames? b true)).toOption | none
  let some ⟨old,oldName⟩ := (names.lookup 29 <|> names.lookup 15).attach | none
  let ⟨single,change⟩ ← verified ((names.filter (fun x => x.1 == 15 || x.1 == 29)).length = 1 ∧ old ≠ requested)
  let req := setSearchPath false requested
  let a ← (nameAssignment b req false).toOption
  let ⟨program,absent,capacity⟩ ← verified (hasProgram (Image.ps a.v) ∧ cacheMarker b = false ∧ a.pool.size = (Image.pool a.v).size)
  let ⟨ix,permit⟩ ← (witness (retainIndices b a.pool a.support.2 a.rs req false a.tags)).toOption
  let ws := ix ++ a.clean.map (fun (i,raw) => ((Image.strtab a.v).file.pos+i,raw))
  let ⟨some (qs,original),basis⟩ ← (witness (versionOriginal a.v b a.rs req)).toOption | none
  let ⟨st,hst⟩ ← shape? b ws
  let ⟨bounded⟩ ← verified (inBounds b ws = true)
  let ⟨layout,hl⟩ ← (witness (Image.versionExtents st b qs)).toOption
  let ⟨i,diff⟩ ← bad? b ws original layout
  have no := denies (keep := a.support.2) bounded hl (List.getElem?_eq_getElem i.isLt) diff
  let ⟨sec,hs⟩ ← (witness (unique ((Image.ss st).toList.filter (·.kind == 0x6fffffff)) "ambiguous alternate version table")).toOption
  let ⟨ptr,hp⟩ ← (witness (unique ((Image.active st).filter (fun r => Row.tag r == 0x6ffffff0)) "ambiguous version operand")).toOption
  let f := format b
  let p := Row.operand ptr
  let word := f.encode sec.va f.width
  let full := ws ++ [(p,word)]
  let ⟨free,authorized⟩ ← verified (inBounds b full = true ∧ apart st p word = true)
  let ⟨g,hg⟩ ← shape? b full
  let ⟨regions,hr⟩ ← (witness (Image.versionExtents g b qs)).toOption
  let ⟨equivalent,paid⟩ ← verified (regions.map (versionBytes b) = original ∧ kept b full (a.support.2 ++ regions.flatMap fileCells))
  have ver := honors free hr equivalent paid
  have out : emit (emit b ws) [(p,word)] = emit b full := by simp only [full,emit,List.foldl_append]
  have choice := pivot (v := a.v) (refs := a.rs) hst no ((shapes bounded _ _).trans hl) hs hp rfl
    (permitsForeign authorized _) (out ▸ hg) (out ▸ ver)
  let q := (Image.operandQuery g b.size).run
  let o := (Image.objectValues g).run
  let ⟨operands,noChange⟩ ← verified (Fit.Local.permits q b full ∧ Fit.Local.permits o b full)
  let ⟨ops,hops⟩ ← (witness (q.run b)).toOption
  have ho : Image.operands g (emit b full) = .ok ops := by
    simpa only [Image.operands,(frame free).1] using (Fit.Local.same q b full operands).trans hops
  let ⟨rr,reread,wanted⟩ ← Fit.referencesAt (Image.pool g) ops ((readings a.rs).map req) ho rfl
  let ⟨os,hOld⟩ ← (witness (Image.dynamicObjects a.v b)).toOption
  let ⟨after,got⟩ ← (witness (o.run b)).toOption
  let ⟨eq⟩ ← verified (after = os)
  have same := got.trans (congrArg Except.ok eq)
  have hObj : Image.dynamicObjects g (emit b full) = .ok os := (Fit.Local.same o b full noChange).trans same
  have keepObj : keepDynamicObjects a.v g b (emit b full) = .ok () := by
    unfold keepDynamicObjects; split
    · rfl
    · simp only [hOld,hObj,bind,Except.bind,beq_self_eq_true]; rfl
  let win (m : Image) (i n : Nat) := (View.schedule b full).area ⟨(Image.strtab m).file.pos+i,n⟩
  let ⟨stored⟩ ← verified (∀ x ∈ a.clean, win a.v x.1 x.2.size = x.2 ∧ win g x.1 x.2.size = x.2)
  have action : edit b req none = .ok (emit b full) := by
    apply Fit.fromChoice (ws := ws) a program absent permit (moves := []) (by simp [place,capacity]; rfl)
      (by simp [ws]) hg basis ver (.inl rfl) (reframe out choice) keepObj reread wanted
    · simpa only [windows,List.all_map,List.all_eq_true,Function.comp_apply,decide_eq_true_eq,win,
        View.schedule_eq,View.area_source] using stored
    · exact .inl (by simp)
  return ⟨full,names,old,dispatch,oldName,single,change,by
    simpa [ResolutionCache.edit,absent] using action⟩

end VersionPivot
