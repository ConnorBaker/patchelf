import OccurrenceErase
import Batteries.Tactic.OpenPrivate

/-! The two private definitions below are the original record reader and interpreter from
    revision 9dea0261884c2040e31ad893565ce64d3274f058. Every input projects to its old result,
    including short input, missing page backings and failed record scans. -/

namespace BindingAgreement
open Editor.Header Editor.ResolutionNote OccurrenceErase
open private segment from OccurrenceErase

private def oldSegment (src : ByteArray) (ps : Array Entry) (p : Entry) (worlds : List (Option Area))
    (desc : ByteArray) : Option (Record × List (Option Record)) := do
  let read (a : Area) := Record.read (format src) p.alignment desc (a.bytes src)
  let nominal ← read p.file
  if p.extent == 0 || !covered ps p || (p.alignment ≥ 4 && p.alignment &&& (p.alignment-1) != 0) then
    return (nominal,worlds.map (Option.map fun a => ⟨a.bytes src,none⟩))
  return (nominal,← worlds.mapM (·.mapM read))

/-- Interpret original roots before dropping their absolute coordinates.
    A surviving named tail needs a fresh section identity without the cache name. -/
private def oldInterpret (src : ByteArray) : Option Meaning := do
  let ⟨some (some desc),[active]⟩ ← (inspect src).toOption | none
  guard (desc == active)
  let ((_,ps),(_,ss)) ← (readDirectory src).toOption
  let scope ← (Editor.Section.inSections src ss).toOption
  let named ← (scope.lookup sectionName).toOption
  guard (named.kind == 7)
  let names ← (ss.toList.drop 1).mapM (fun s => (Editor.StringPool.lookup scope.2 s.nameIndex).toOption)
  guard (names.count sectionName == 1)
  let namedBytes := named.file.bytes src
  let some head ← frame? (format src) namedBytes 4 desc true | none
  -- The named reader accepts a foreign head too. Require an actual cache
  -- record at that elected position before removing anything from this section.
  guard ((← frame? (format src) namedBytes 4 desc) == some head)
  let sections := (ss.toList.filter (·.kind == 7)).map fun s =>
    Record.mk (s.file.bytes src) (if s.base == named.base then some head else none)
  let (_,sites) ← ((carriers src.size pure).run.run src).toOption
  let programs := ps.toList.filter (·.kind == 4)
  guard (programs.length == sites.length)
  let pieces ← (programs.zip sites).mapM fun (p,file,worlds) => do
    guard (p.file == file)
    oldSegment src ps p worlds desc
  return (sections,pieces)


private theorem projectMapM (xs : List α) (f : α → Option β) (g : α → Option γ) (p : β → γ)
    (e : ∀ x, (f x).map p = g x) :
    (xs.mapM f).map (List.map p) = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,← e x,← ih]
    cases f x <;> cases xs.mapM f <;> rfl

private def forget (x : Entry × Record × List (Option (Area × Record))) :=
  (x.2.1,x.2.2.map (Option.map Prod.snd))

private theorem projectedSegment (src : ByteArray) (ps : Array Entry) (p : Entry)
    (worlds : List (Option Area)) (desc : ByteArray) :
    (segment src ps p worlds desc).map forget = oldSegment src ps p worlds desc := by
  simp only [segment,oldSegment,bind,Option.map_bind,Function.comp_def]
  apply Option.bind_congr
  intro nominal _
  split
  · simp [pure,forget,List.map_map,Function.comp_def]
  · let read (a : Area) := Record.read (format src) p.alignment desc (a.bytes src)
    have each (o : Option Area) :
        (o.mapM (fun a => (a,·) <$> read a)).map (Option.map Prod.snd) = o.mapM read := by
      cases o with
      | none => rfl
      | some a => simp only [Option.mapM_some]; cases read a <;> rfl
    rw [← projectMapM worlds _ _ _ each]
    generalize worlds.mapM (fun (o : Option Area) => o.mapM fun a => (a,·) <$> read a) = pages
    cases pages <;> rfl

private theorem mapThrough {o : Option α} {f : α → Option β} {g : α → Option γ} {p : β → γ}
    (h : ∀ a, (f a).map p = g a) : (o.bind f).map p = o.bind g := by
  cases o with | none => rfl | some a => exact h a

private theorem projectedRows (src : ByteArray) (ps : Array Entry) (desc : ByteArray)
    (xs : List (Entry × Area × List (Option Area))) :
    (xs.mapM (fun x => (guard (x.1.file == x.2.1) : Option Unit).bind fun _ =>
      segment src ps x.1 x.2.2 desc)).map (List.map forget) =
    xs.mapM (fun x => (guard (x.1.file == x.2.1) : Option Unit).bind fun _ =>
      oldSegment src ps x.1 x.2.2 desc) := by
  apply projectMapM
  intro x
  apply mapThrough
  intro _
  exact projectedSegment _ _ _ _ _

/-- Source bindings project to the exact pre-binding response for every byte array. -/
theorem original (src : ByteArray) : interpret src = oldInterpret src := by
  unfold interpret observe? sectionRecords? oldInterpret
  simp only [bind,Option.bind_assoc,pure]
  apply mapThrough
  rintro ⟨_|(_|desc),_|⟨active,_|⟨_,_⟩⟩⟩ <;> try rfl
  repeat' (apply mapThrough; intro _)
  rename_i elected
  cases elected with
  | none => rfl
  | some head =>
    dsimp only
    simp only [Option.bind_assoc,Option.bind_some]
    repeat' (apply mapThrough; intro _)
    rw [← projectedRows]
    generalize List.mapM (m := Option) _ _ = pieces
    cases pieces <;> simp [Option.bind,Bindings.meaning,List.map_map,forget,Function.comp_def]

private theorem keeps (f : α → Option β) (p : β → α) (step : ∀ a b, f a = some b → p b = a)
    {xs : List α} : ∀ {ys}, xs.mapM f = some ys → ys.map p = xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys seen
    cases fx : f x <;> cases rest : xs.mapM f <;> simp [fx,rest] at seen
    subst ys
    simp [step _ _ fx,ih rest]

/-- Equal payloads at distinct file positions still retain their original ordered page bindings. -/
theorem electedWorlds {src old p areas d p' r worlds}
    (success : segment src old p areas d = some (p',r,worlds)) :
    p' = p ∧ worlds.map (Option.map Prod.fst) = areas := by
  unfold segment at success
  dsimp only at success
  cases nom : Record.read (format src) p.alignment d (p.file.bytes src) with
  | none => simp [nom] at success
  | some n =>
    simp [nom] at success
    split at success
    · obtain ⟨rfl,rfl,rfl⟩ := success
      simp [List.map_map,Function.comp_def]
    · let read (a : Area) := Record.read (format src) p.alignment d (a.bytes src)
      cases found : areas.mapM (fun o => o.mapM fun a => (a,·) <$> read a) with
      | none => simp [read] at found; simp [found] at success
      | some ws =>
        simp [read] at found
        simp [found] at success
        obtain ⟨rfl,rfl,rfl⟩ := success
        refine ⟨rfl,keeps _ _ ?_ found⟩
        rintro (_|a) b h
        · simpa using congrArg (Option.map Prod.fst) (by simpa using h.symm : b = none)
        · cases seen : Record.read (format src) p.alignment d (a.bytes src) <;> simp [seen] at h
          subst b
          rfl

end BindingAgreement
