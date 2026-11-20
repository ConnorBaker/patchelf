import NameWalkDefs
import Patchelf.Elf.MappedPathSet
namespace Patchelf.Elf.ClassView.RoleWalk
open NameWalk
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

abbrev linkView (f : Rs → PathStrings → α) (rs : Array PathNameRole) := rs.map (fun r => f r.rows r.strings)
abbrev runtimeView (f : Rs → PathStrings → α) (rs : List PathNameRole) := rs.map (fun r => (r.symbols,f r.rows r.strings))
abbrev worldView (f : Rs → PathStrings → α) (ws : Worlds) := ws.map (fun w => (w.1,runtimeView f w.2))

abbrev runtimeResources (f : Rs → PathStrings → α) (rs : List PathNameRole) := rs.map (fun r => (r.layers,r.symbols,f r.rows r.strings))
abbrev worldResources (f : Rs → PathStrings → α) (ws : Worlds) := ws.map (fun w => (w.1,runtimeResources f w.2))

abbrev extentLinks (f : Rs → PathStrings → α) (rs : Array PathNameRole) :=
  rs.map fun r => (r.extent,f r.rows r.strings)

abbrev poolRoles (p : Span → ByteArray → β) (f : Rs → PathStrings → α) (rs : List PathNameRole) :=
  rs.map fun r => (r.layers,r.symbols,(p r.extent r.pool,r.uses),f r.rows r.strings)
abbrev poolWorlds (p : Span → ByteArray → β) (f : Rs → PathStrings → α) (ws : Worlds) :=
  ws.map fun w => (w.1,poolRoles p f w.2)

set_option linter.unnecessarySimpa false in
set_option linter.unusedSimpArgs false in
theorem reads_with_images (poolMeaning outMeaning : Span → ByteArray → β) (leftText rightText : Rs → PathStrings → α) {v : View} {f : Format} {a b : ByteArray} {ws : List World}
    (ha : Fixed v f a ws) (hb : Fixed v f b ws) (secs : SectionsKeep v f a b)
    (strongLink : ∀ sec ∈ v.sections, sec.kind = 6 → ∀ pool, v.sections[sec.link]? = some pool →
      ∀ i j u t, f.rows a ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok i → f.rows b ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok j → pathRoleStrings (pool.file.bytes a) i = .ok u → pathRoleStrings (pool.file.bytes b) j = .ok t → leftText i u = rightText j t)
    (each : ∀ w ∈ ws, ∀ o ∈ w.2.2, ∃ r : RolePair f v a b w.2.1 o,
      (∀ ea eb : Span, (v.dynamicExtents a o)[0]? = some ea → (v.dynamicExtents b o)[0]? = some eb →
        poolMeaning ⟨r.addrA,ea.len⟩ r.poolA = outMeaning ⟨r.addrB,eb.len⟩ r.poolB) ∧ ∀ u t, pathRoleStrings r.poolA r.rowsA = .ok u → pathRoleStrings r.poolB r.rowsB = .ok t →
        leftText r.rowsA u = rightText r.rowsB t) :
    Both (fun x y : Option PathNameSource => ∃ u t, x=some u ∧ y=some t ∧ u.view=v ∧ t.view=v ∧
      u.symbols=t.symbols ∧ extentLinks leftText u.linked = extentLinks rightText t.linked ∧
      poolWorlds poolMeaning leftText u.worlds=poolWorlds outMeaning rightText t.worlds) (pathNameSource a) (pathNameSource b) := by
  have fa := ha.activeFile
  have fb := hb.activeFile
  unfold active at fa fb
  simp only [pathNameSource,ha.format,hb.format,okPure,okBind,fa,fb,Bool.false_eq_true,↓reduceIte,ha.viewOK,hb.viewOK]
  apply bindBoth (fun (x y : MProd (Array PathNameRole) DeclaredSymbolNames) => x.2=y.2 ∧ extentLinks leftText x.1 = extentLinks rightText y.1)
  · rw [← Array.forIn_toList,← Array.forIn_toList]
    refine loop _ _ ?_ ⟨rfl,by simp [extentLinks]⟩
    intro sec mem x y eq
    unfold PathNameSource.linkedStep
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
        have kept := strongLink sec (by simpa using mem) six p hp r r' s s' hr hr' hs hs'
        exact ⟨_,_,rfl,rfl,eq.1,by simpa [extentLinks,kept] using congrArg (fun t => t.push (sec.file,rightText r' s')) eq.2⟩
    · exact ⟨x,y,by simp [live,bind,Except.bind,pure,Except.pure],by simp [live,bind,Except.bind,pure,Except.pure],eq⟩
  · intro x y eq
    rcases x with ⟨left,sa⟩
    rcases y with ⟨right,sb⟩
    dsimp only at eq
    obtain ⟨rfl,links⟩ := eq
    by_cases dyn : (v.segments.any (·.kind == 2)) = true
    · simp only [dyn,if_true,ha.worlds,hb.worlds,okBind]
      apply bindBoth (fun x y : Worlds => poolWorlds poolMeaning leftText x = poolWorlds outMeaning rightText y)
      · refine loop _ ws ?_ (by rfl)
        intro w member x y eq
        unfold PathNameSource.worldStep
        obtain ⟨pg,ls,os⟩ := w
        dsimp only
        apply continueLoop (fun (us vs : List PathNameRole) => poolRoles poolMeaning leftText us = poolRoles outMeaning rightText vs)
        · refine loop _ os ?_ (by rfl)
          intro o inOrigins u w related
          unfold PathNameSource.runtimeStep
          obtain ⟨r,pools,strings⟩ := each (pg,ls,os) member o inOrigins
          obtain ⟨ea,he⟩ := r.extentA
          obtain ⟨eb,he'⟩ := r.extentB
          have ps := pools ea eb he he'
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
                  exact ⟨_,_,rfl,rfl,by simp only [poolRoles,List.map_append,List.map_cons,List.map_nil]; exact app2 related (by simp [both,ps])⟩
          · simp only [named,↓reduceIte,okBind,hf,hf']
            exact ⟨_,_,rfl,rfl,by simp only [poolRoles,List.map_append,List.map_cons,List.map_nil]; exact app2 related (by simp [both,ps])⟩
        · intro as bs h
          exact ⟨_,_,rfl,rfl,by simp only [poolWorlds,List.map_append,List.map_cons,List.map_nil]; exact app2 eq (by simp [h])⟩
      · intro x y eq
        exact ⟨_,_,rfl,rfl,_,_,rfl,rfl,rfl,rfl,rfl,links,eq⟩
    · simp only [dyn,↓reduceIte]
      exact ⟨_,_,rfl,rfl,_,_,rfl,rfl,rfl,rfl,rfl,links,rfl⟩

abbrev reads_with_pool {α : Type u} {β : Type v} (p : Span → ByteArray → β) := @reads_with_images β α p p

theorem reads_with_resources (leftText rightText : Rs → PathStrings → α) {v : View} {f : Format} {a b : ByteArray} {ws : List World}
    (ha : Fixed v f a ws) (hb : Fixed v f b ws) (secs : SectionsKeep v f a b)
    (strongLink : ∀ sec ∈ v.sections, sec.kind = 6 → ∀ pool, v.sections[sec.link]? = some pool →
      ∀ i j u t, f.rows a ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok i → f.rows b ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok j → pathRoleStrings (pool.file.bytes a) i = .ok u → pathRoleStrings (pool.file.bytes b) j = .ok t → leftText i u = rightText j t)
    (each : ∀ w ∈ ws, ∀ o ∈ w.2.2, ∃ r : RolePair f v a b w.2.1 o,
      ∀ u t, pathRoleStrings r.poolA r.rowsA = .ok u → pathRoleStrings r.poolB r.rowsB = .ok t →
        leftText r.rowsA u = rightText r.rowsB t) :
    Both (fun x y : Option PathNameSource => ∃ u t, x=some u ∧ y=some t ∧ u.view=v ∧ t.view=v ∧
      u.symbols=t.symbols ∧ linkView leftText u.linked = linkView rightText t.linked ∧
      worldResources leftText u.worlds=worldResources rightText t.worlds) (pathNameSource a) (pathNameSource b) := by
  obtain ⟨_,_,rx,ry,u,t,rfl,rfl,vu,vt,sy,links,worlds⟩ :=
    reads_with_pool (fun _ _ => ()) _ _ ha hb secs strongLink (fun w hw o ho => by
      obtain ⟨r,h⟩ := each w hw o ho
      exact ⟨r,fun _ _ _ _ => rfl,h⟩)
  refine ⟨_,_,rx,ry,u,t,rfl,rfl,vu,vt,sy,?_,?_⟩
  · simpa [extentLinks,linkView,Array.map_map,Function.comp_def] using congrArg (Array.map Prod.snd) links
  · simpa [poolWorlds,poolRoles,worldResources,runtimeResources,List.map_map,Function.comp_def] using
    congrArg (List.map fun (w : Nat × List (List LoadPages × DeclaredSymbolNames × (Unit × Array (Nat × Nat × Nat)) × α)) =>
      (w.1,w.2.map fun r => (r.1,r.2.1,r.2.2.2))) worlds

theorem reads_of_steps (leftText rightText : Rs → PathStrings → α) {v : View} {f : Format} {a b : ByteArray} {ws : List World}
    (ha : Fixed v f a ws) (hb : Fixed v f b ws) (secs : SectionsKeep v f a b)
    (strongLink : ∀ sec ∈ v.sections, sec.kind = 6 → ∀ pool, v.sections[sec.link]? = some pool →
      ∀ i j u t, f.rows a ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok i → f.rows b ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok j → pathRoleStrings (pool.file.bytes a) i = .ok u → pathRoleStrings (pool.file.bytes b) j = .ok t → leftText i u = rightText j t)
    (each : ∀ w ∈ ws, ∀ o ∈ w.2.2, ∃ r : RolePair f v a b w.2.1 o,
      ∀ u t, pathRoleStrings r.poolA r.rowsA = .ok u → pathRoleStrings r.poolB r.rowsB = .ok t →
        leftText r.rowsA u = rightText r.rowsB t) :
    Both (fun x y : Option PathNameSource => ∃ u v, x=some u ∧ y=some v ∧
      u.symbols=v.symbols ∧ linkView leftText u.linked = linkView rightText v.linked ∧
      worldView leftText u.worlds=worldView rightText v.worlds) (pathNameSource a) (pathNameSource b) := by
  obtain ⟨_,_,rx,ry,u,v',rfl,rfl,_,_,syms,links,worlds⟩ :=
    reads_with_resources _ _ ha hb secs strongLink each
  refine ⟨_,_,rx,ry,u,v',rfl,rfl,syms,links,?_⟩
  simpa [worldResources,runtimeResources,worldView,runtimeView,List.map_map,Function.comp_def] using
    congrArg (List.map fun (w : Nat × List (List LoadPages × DeclaredSymbolNames × α)) =>
      (w.1,w.2.map Prod.snd)) worlds

end Patchelf.Elf.ClassView.RoleWalk
#print axioms Patchelf.Elf.ClassView.RoleWalk.reads_of_steps
