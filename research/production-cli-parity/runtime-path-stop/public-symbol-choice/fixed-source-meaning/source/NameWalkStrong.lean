import NameWalkDefs
namespace Patchelf.Elf.ClassView.NameWalk
private theorem fields {f : Format} {v : View} {a b : ByteArray} {layers : List LoadPages}
    {addr n : Nat} {pa pb : ByteArray}
    (h : Both Eq (tableNames f v a layers addr n pa) (tableNames f v b layers addr n pb)) :
    ∃ x y names, v.runtimeBytes (some layers) a addr n = .ok x ∧
      v.runtimeBytes (some layers) b addr n = .ok y ∧ StoredRunpath.names f x pa = .ok names ∧
      StoredRunpath.names f y pb = .ok names := by
  rcases h with ⟨z,_,ha,hb,rfl⟩
  cases hx : v.runtimeBytes (some layers) a addr n with
  | error e => simp [tableNames,hx,bind,Except.bind] at ha
  | ok x =>
    cases hy : v.runtimeBytes (some layers) b addr n with
    | error e => simp [tableNames,hy,bind,Except.bind] at hb
    | ok y => exact ⟨x,y,z,rfl,rfl,by simpa [tableNames,hx,bind,Except.bind] using ha,
      by simpa [tableNames,hy,bind,Except.bind] using hb⟩

private theorem app2 {x y s t : List α} (h : x = y) (g : s = t) : x++s = y++t := by rw [h,g]
private theorem okBind {a : α} {k : α → E β} : Bind.bind (.ok a : E α) k = k a := rfl
private theorem okPure (a : α) : (pure a : E α) = .ok a := rfl

private theorem continueLoop {s : γ → δ → Prop} (r : α → β → Prop) {k : α → E (ForInStep γ)} {l : β → E (ForInStep δ)}
    (h : Both r x y) (step : ∀ a b, r a b → ∃ c d, k a = .ok (.yield c) ∧ l b = .ok (.yield d) ∧ s c d) :
    ∃ c d, (x >>= k) = .ok (.yield c) ∧ (y >>= l) = .ok (.yield d) ∧ s c d := by
  rcases h with ⟨a,b,rfl,rfl,h⟩; exact step a b h

def readRefs (f : Format) (bs : ByteArray) (sec pool : Section) : E PathStrings := do
  pathRoleStrings (pool.file.bytes bs) (← f.rows bs ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩)

abbrev linkView (f : PathStrings → α) (rs : Array PathNameRole) := rs.map (fun r => f r.strings)
abbrev runtimeView (f : PathStrings → α) (rs : List PathNameRole) := rs.map (fun r => (r.symbols,f r.strings))
abbrev worldView (f : PathStrings → α) (ws : Worlds) := ws.map (fun w => (w.1,runtimeView f w.2))

set_option linter.unnecessarySimpa false in
set_option linter.unusedSimpArgs false in
theorem reads_of_steps (leftText rightText : PathStrings → α) {v : View} {f : Format} {a b : ByteArray} {ws : List World}
    (ha : Fixed v f a ws) (hb : Fixed v f b ws) (secs : SectionsKeep v f a b)
    (strongLink : ∀ sec ∈ v.sections, sec.kind = 6 → ∀ pool, v.sections[sec.link]? = some pool →
      ∀ u t, readRefs f a sec pool = .ok u → readRefs f b sec pool = .ok t → leftText u = rightText t)
    (each : ∀ w ∈ ws, ∀ o ∈ w.2.2, ∃ r : RolePair f v a b w.2.1 o,
      ∀ u t, pathRoleStrings r.poolA r.rowsA = .ok u → pathRoleStrings r.poolB r.rowsB = .ok t →
        leftText u = rightText t) :
    Both (fun x y : Option PathNameSource => ∃ u v, x=some u ∧ y=some v ∧
      u.symbols=v.symbols ∧ linkView leftText u.linked = linkView rightText v.linked ∧
      worldView leftText u.worlds=worldView rightText v.worlds) (pathNameSource a) (pathNameSource b) := by
  have fa := ha.activeFile
  have fb := hb.activeFile
  unfold active at fa fb
  simp only [pathNameSource,ha.format,hb.format,okPure,okBind,fa,fb,Bool.false_eq_true,↓reduceIte,ha.viewOK,hb.viewOK]
  apply bindBoth (fun (x y : MProd (Array PathNameRole) DeclaredSymbolNames) => x.2=y.2 ∧ linkView leftText x.1 = linkView rightText y.1)
  · rw [← Array.forIn_toList,← Array.forIn_toList]
    refine loop _ _ ?_ ⟨rfl,by simp [linkView]⟩
    intro sec mem x y eq
    by_cases live : (sec.kind == 11 || sec.kind == 6) = true
    · obtain ⟨p,hp,fitA,fitB,keep⟩ := secs.linked sec (by simpa using mem) live
      simp only [live,if_true,hp,fitA,fitB,need,okPure,okBind,↓reduceIte]
      by_cases sym : (sec.kind == 11) = true
      · simp only [sym,if_true] at keep
        rcases keep with ⟨n,_,lhs,rhs,rfl⟩
        simp only [live,hp,fitA,fitB,need,okPure,okBind,sym,lhs,rhs,↓reduceIte]
        exact ⟨_,_,rfl,rfl,by simpa using congrArg (·.push n) eq.1,eq.2⟩
      · simp only [sym,↓reduceIte] at keep
        obtain ⟨⟨r,s,hr,hs⟩,⟨r',s',hr',hs'⟩⟩ := keep
        simp only [live,hp,fitA,fitB,need,okPure,okBind,sym,hr,hs,hr',hs',↓reduceIte]
        have six : sec.kind = 6 := by simpa [sym] using live
        have kept := strongLink sec (by simpa using mem) six p hp s s' (by simp [readRefs,hr,hs,bind,Except.bind])
          (by simp [readRefs,hr',hs',bind,Except.bind])
        exact ⟨_,_,rfl,rfl,eq.1,by simpa [linkView,kept] using congrArg (fun t => t.push (rightText s')) eq.2⟩
    · exact ⟨x,y,by simp [live,bind,Except.bind,pure,Except.pure],by simp [live,bind,Except.bind,pure,Except.pure],eq⟩
  · intro x y eq
    rcases x with ⟨left,sa⟩
    rcases y with ⟨right,sb⟩
    dsimp only at eq
    obtain ⟨rfl,links⟩ := eq
    by_cases dyn : (v.segments.any (·.kind == 2)) = true
    · simp only [dyn,if_true,ha.worlds,hb.worlds,okBind]
      apply bindBoth (fun x y : Worlds => worldView leftText x = worldView rightText y)
      · refine loop _ ws ?_ (by rfl)
        intro w member x y eq
        obtain ⟨pg,ls,os⟩ := w
        dsimp only
        apply continueLoop (fun (us vs : List PathNameRole) => runtimeView leftText us = runtimeView rightText vs)
        · refine loop _ os ?_ (by rfl)
          intro o inOrigins u w related
          obtain ⟨r,strings⟩ := each (pg,ls,os) member o inOrigins
          obtain ⟨ea,he⟩ := r.extentA
          obtain ⟨eb,he'⟩ := r.extentB
          obtain ⟨p,hr⟩ := r.readA
          obtain ⟨q,hr'⟩ := r.readB
          obtain ⟨refs,hf⟩ := r.refsA
          obtain ⟨refs',hf'⟩ := r.refsB
          have both := strings refs refs' hf hf'
          simp only [r.dynA,r.dynB,okBind,he,he',hr,hr',hf,hf',←r.present]
          by_cases named : (r.rowsA.any (fun row => row.1 == 6)) = true
          · obtain ⟨live⟩ := r.names named
            simp only [named,if_true,live.addrA,live.addrB,live.countA,live.countB,okBind]
            by_cases stride : (bounds live.counts).any (fun n => n.any (· > 0)) = true
            all_goals have rawStride := stride
            all_goals unfold bounds at rawStride
            all_goals first
              | have ⟨l,h⟩ := live.stride stride
                simp only [rawStride,if_true,l,h,okBind,beq_self_eq_true,need,okPure,↓reduceIte]
              | simp only [rawStride,↓reduceIte]
            all_goals
              apply continueLoop (@Eq DeclaredSymbolNames)
              · rw [←Array.forIn_toList,←Array.forIn_toList]
                refine loop _ _ ?_ (by rfl)
                intro sec mem a b ht
                subst b
                obtain ⟨l,r,ns,l1,r1,l2,r2⟩ := fields (live.sect sec (by simpa using mem))
                simp only [l1,r1,l2,r2,okBind]
                exact ⟨_,_,rfl,rfl,rfl⟩
              · intro a b ht
                subst b
                apply continueLoop (@Eq DeclaredSymbolNames)
                · refine loop _ _ ?_ (by rfl)
                  intro opt mem a b ht
                  subst b
                  cases opt with
                  | none => exact ⟨_,_,rfl,rfl,rfl⟩
                  | some n =>
                    obtain ⟨l,r,ns,l1,r1,l2,r2⟩ := fields (live.bound n mem)
                    simp only [l1,r1,l2,r2,okBind]
                    exact ⟨_,_,rfl,rfl,rfl⟩
                · intro a b ht
                  subst b
                  exact ⟨_,_,rfl,rfl,by simp only [runtimeView,List.map_append,List.map_cons,List.map_nil]; exact app2 related (by simp [both])⟩
          · simp only [named,↓reduceIte,okBind,hf,hf']
            exact ⟨_,_,rfl,rfl,by simp only [runtimeView,List.map_append,List.map_cons,List.map_nil]; exact app2 related (by simp [both])⟩
        · intro as bs h
          exact ⟨_,_,rfl,rfl,by simp only [worldView,List.map_append,List.map_cons,List.map_nil]; exact app2 eq (by simp [h])⟩
      · intro x y eq
        exact ⟨_,_,rfl,rfl,_,_,rfl,rfl,rfl,links,eq⟩
    · simp only [dyn,↓reduceIte]
      exact ⟨_,_,rfl,rfl,_,_,rfl,rfl,rfl,links,rfl⟩

private theorem symbolsFromWorlds {before after : PathStrings → α}
    (h : worldView before x = worldView after y) : syms x = syms y := by
  have projection := congrArg (List.map (fun (w : Nat × List (DeclaredSymbolNames × α)) =>
    (w.1,w.2.map Prod.fst))) h
  simpa [worldView,runtimeView,syms,List.map_map,Function.comp_def] using projection

private theorem stringsFromWorlds {before after : PathStrings → α}
    (h : worldView before x = worldView after y) :
    x.map (fun w => (w.1,w.2.map (fun r => before r.strings))) =
    y.map (fun w => (w.1,w.2.map (fun r => after r.strings))) := by
  have projection := congrArg (List.map (fun (w : Nat × List (DeclaredSymbolNames × α)) =>
    (w.1,w.2.map Prod.snd))) h
  simpa [worldView,runtimeView,List.map_map,Function.comp_def] using projection

structure TextKeep (f : Format) (v : View) (a b : ByteArray) (ws : List World)
    (before after : PathStrings → α) : Prop where
  link : ∀ sec ∈ v.sections, sec.kind = 6 → ∀ pool, v.sections[sec.link]? = some pool →
    ∀ u t, readRefs f a sec pool = .ok u → readRefs f b sec pool = .ok t → before u = after t
  world : ∀ w ∈ ws, ∀ o ∈ w.2.2, ∃ r : RolePair f v a b w.2.1 o,
    ∀ u t, pathRoleStrings r.poolA r.rowsA = .ok u → pathRoleStrings r.poolB r.rowsB = .ok t →
      before u = after t

private theorem meaning_same (l r : PathNameSource) (s : l.symbols = r.symbols)
    (links : linkView PathStrings.withoutPaths l.linked = linkView id r.linked)
    (worlds : worldView PathStrings.withoutPaths l.worlds = worldView id r.worlds) :
    l.meaning.withoutPaths = r.meaning := by
  have names := symbolsFromWorlds worlds
  have strings := stringsFromWorlds worlds
  rcases l with ⟨_,ls,ll,lw⟩
  rcases r with ⟨_,rs,rl,rw⟩
  dsimp only at s links names strings
  simp only [PathNameSource.meaning,PathNameMeaning.withoutPaths]
  congr 1
  · exact Prod.ext s names
  · simpa [linkView,Array.map_map,Function.comp_def] using links
  · simpa [List.map_map,Function.comp_def] using strings

theorem removed_of_steps {v : View} {f : Format} {a b : ByteArray} {ws : List World}
    (ha : Fixed v f a ws) (hb : Fixed v f b ws) (secs : SectionsKeep v f a b)
    (same : TextKeep f v a b ws PathStrings.withoutPaths id) :
    ∃ m, pathNameRoles a = .ok (some m) ∧ pathNameRoles b = .ok (some m.withoutPaths) := by
  obtain ⟨_,_,ha,hb,l,r,rfl,rfl,s,links,worlds⟩ := reads_of_steps _ _ ha hb secs same.link same.world
  refine ⟨l.meaning,by rw [pathNameRoles,ha]; rfl,?_⟩
  rw [pathNameRoles,hb]
  exact congrArg (fun m => Except.ok (some m)) (meaning_same l r s links worlds).symm

theorem symbols_of_steps {v : View} {f : Format} {a b : ByteArray} {ws : List World}
    (ha : Fixed v f a ws) (hb : Fixed v f b ws) (secs : SectionsKeep v f a b)
    (each : ∀ w ∈ ws, ∀ o ∈ w.2.2, Nonempty (RolePair f v a b w.2.1 o)) :
    ∃ sym, pathSymbolNames a = .ok (some sym) ∧ pathSymbolNames b = .ok (some sym) := by
  have trivial : TextKeep f v a b ws (fun _ => ()) (fun _ => ()) :=
    ⟨by intros; rfl,by
      intro w hw o ho
      obtain ⟨r⟩ := each w hw o ho
      exact ⟨r,by intros; rfl⟩⟩
  obtain ⟨_,_,ha,hb,l,r,rfl,rfl,s,_,worlds⟩ := reads_of_steps _ _ ha hb secs trivial.link trivial.world
  have names := symbolsFromWorlds worlds
  exact ⟨(l.symbols,syms l.worlds),by rw [pathSymbolNames,pathNameRoles,ha]; rfl,by
    rw [pathSymbolNames,pathNameRoles,hb,s,names]; rfl⟩

end Patchelf.Elf.ClassView.NameWalk
#print axioms Patchelf.Elf.ClassView.NameWalk.removed_of_steps
#print axioms Patchelf.Elf.ClassView.NameWalk.symbols_of_steps
