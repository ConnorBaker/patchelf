import ScheduleRights
import LinkedNamesHeld
import RecordExtent
import CrossVersionSections
open Patchelf.Elf ClassView StoredNeeded MappedPathSet CacheRoles ResolutionCache.Phases
namespace FitRights
private theorem map_read {fn : α → Except String β} {xs : List α}
    (hit : xs.mapM fn = .ok ys) (mem : x ∈ xs) : ∃ y ∈ ys, fn x = .ok y := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons a xs ih =>
    rw [List.mapM_cons] at hit
    obtain ⟨b,hb,hit⟩ := stepOk hit
    cases tail : xs.mapM fn with
    | error e => simp [tail,bind,Except.bind] at hit
    | ok bs =>
      simp [tail,bind,Except.bind,pure,Except.pure] at hit
      subst ys
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨b,by simp,hb⟩
      · obtain ⟨y,hy,ok⟩ := ih tail h
        exact ⟨y,List.mem_cons_of_mem _ hy,ok⟩

private theorem rootSection (hm : r ∈ roots v count) :
    ∃ sec ∈ v.sections, sec.kind = 0x6ffffffe ∧ sec.file = r.area := by
  obtain ⟨⟨sec,i⟩,member,root⟩ := List.mem_filterMap.mp hm
  simp only [rootAt] at root
  split at root
  next good =>
    cases root
    exact ⟨sec,Array.fst_mem_of_mem_zipIdx (Array.mem_toList_iff.mp member),by simpa using good,rfl⟩
  next => contradiction

private theorem heldName {rs : List Span} {ws : Words} {pool : Span} {name : ByteArray}
    (found : (StringTable.mk (pool.bytes src)).lookup i = some name)
    (keep : ∀ s ∈ rs, s.pos+s.len ≤ src.size → Licensed src ws [s])
    (member : versionNameSpan pool i name ∈ rs) : LiveName src ws pool i := by
  have room := (Patchelf.Research.VerdefPath.lookup_support found).1
  simp only [Span.bytes,ByteArray.size_extract] at room
  exact ⟨name,found,keep _ member (by dsimp [versionNameSpan]; omega)⟩

theorem planRoot {src : ByteArray} (plan : OriginalComparison.Source opts src text e)
    (selected : pathNameSource src = .ok (some s)) (root : r ∈ roots s.view (countAt s.view src)) :
    LiveRoot src plan.words s.view.format r := by
  obtain ⟨s',rs,chosen,version,keep⟩ := schedule_reads plan
  rw [selected] at chosen; cases chosen
  obtain ⟨initial,linked,enroll⟩ := linked_names version
  rw [sectionsWith_roots] at linked
  obtain ⟨byWord,used,decoder⟩ := map_read linked root
  unfold decodeWith at decoder
  cases pair : r.linked with
  | none => simp [pair,throw] at decoder
  | some x =>
    obtain ⟨kind,pool⟩ := x
    simp only [pair] at decoder
    obtain ⟨_,areaOK,decoder⟩ := stepOk decoder
    obtain ⟨_,_,decoder⟩ := stepOk decoder
    obtain ⟨⟨words,trace⟩,walk,byName⟩ := stepOk decoder
    by_cases valid : r.area.within src.size = true ∧ kind = 3 ∧ pool.within src.size = true
    · obtain ⟨areaFit,rfl,poolFit⟩ := valid
      have bound : r.area.pos+r.area.len ≤ src.size := by simpa [Span.within] using areaFit
      have held := keep r.area bound (.inr (rootSection root))
      obtain ⟨wordsFit,traceFit⟩ := versionExtent walk (Nat.le_refl _)
      refine ⟨pool,words,trace,pair,areaFit,poolFit,walk,subreads held traceFit,?_⟩
      intro w hw
      obtain ⟨pos,word,lo,hi⟩ := wordsFit w hw
      have single : Licensed src plan.words [w] := by
        apply subreads held
        intro t ht; have : t = w := by simpa using ht
        subst t; rw [word]; exact ⟨by dsimp at *; omega,by dsimp at *; omega⟩
      obtain ⟨spans,hsp,read⟩ := map_read byName hw
      unfold projectWord at read
      cases name : (StringTable.mk (pool.bytes src)).lookup (s.view.format.read src w.pos w.len) with
      | none => simp [name,throw] at read
      | some provider =>
        simp only [name] at read
        obtain ⟨⟨req,trace⟩,reqRead,eq⟩ := stepOk read
        cases eq
        have keepName {i n} (look : (StringTable.mk (pool.bytes src)).lookup i = some n)
            (hn : versionNameSpan pool i n ∈ versionNameSpans pool _ provider req) :
            LiveName src plan.words pool i :=
          heldName look (fun x hx bound => keep x bound (.inl hx))
            (enroll _ (List.mem_flatten.mpr ⟨_,List.mem_flatten.mpr ⟨_,used,hsp⟩,hn⟩))
        refine ⟨single,keepName name (by simp [versionNameSpans]),req,trace,reqRead,
          subreads held (requirementExtent (wordsFit w hw) reqRead),?_⟩
        intro t ht
        obtain ⟨a,ha,look⟩ := (requirement_support reqRead t ht).2.2
        apply keepName look
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ha,rfl⟩)
    · simp [need,Bool.and_eq_true,valid,and_assoc] at areaOK
end FitRights
