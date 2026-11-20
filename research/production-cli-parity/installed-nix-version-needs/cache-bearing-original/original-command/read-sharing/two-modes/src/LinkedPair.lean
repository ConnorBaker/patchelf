import LinkedAcquisition
import RoleOutcome
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open Patchelf.Research Soname PathPublication RoleOutcome
namespace CacheRoles
variable (force : Bool)

abbrev LinkedAdmission (raw : ByteArray) := (a : Rows) → (p : ByteArray) → (x : PathStrings) →
  (b : Rows) → (q : ByteArray) → (y : PathStrings) →
  pathRoleStrings p a = .ok x → pathRoleStrings q b = .ok y →
  Except String (PLift (RoleOutcome.left raw force a x = RoleOutcome.right b y))

private abbrev OldRows (raw : ByteArray) (s : LinkedState) := s.fst.map (fun r => RoleOutcome.left raw force r.rows r.strings)
private abbrev NewRows (s : LinkedState) := s.fst.map (fun r => RoleOutcome.right r.rows r.strings)

structure LinkedAnswer (src raw : ByteArray) (xs ys : Words) (v : View) where
  old : LinkedState
  fresh : LinkedState
  oldRead : forIn v.sections (⟨#[],#[]⟩ : LinkedState) (linkedStep v (emit src xs)) = .ok old
  freshRead : forIn v.sections (⟨#[],#[]⟩ : LinkedState) (linkedStep v (emit src ys)) = .ok fresh
  symbols : old.snd = fresh.snd
  roles : old.fst.map (fun r => RoleOutcome.left raw force r.rows r.strings) =
    fresh.fst.map (fun r => RoleOutcome.right r.rows r.strings)

private def note (raw : ByteArray) (a b : LinkedState) := a.snd=b.snd ∧ OldRows force raw a=NewRows b

private def pairStep (src raw : ByteArray) (xs ys : Words) (v : View) (accept : LinkedAdmission force raw)
    (sec : ClassView.Section) (a b : LinkedState) (before : note force raw a b) :
    Except String {next : LinkedState × LinkedState //
      linkedStep v (emit src xs) sec a = .ok (.yield next.1) ∧
      linkedStep v (emit src ys) sec b = .ok (.yield next.2) ∧ note force raw next.1 next.2} := do
  if live : (sec.kind == 11 || sec.kind == 6) = true then
    match hp : v.sections[sec.link]? with
    | none => throw "missing linked string table"
    | some pool =>
      let ⟨fits⟩ ← demand ((sec.file.within src.size && pool.file.within src.size) = true) "name source outside file"
      if sym : (sec.kind == 11) = true then
        let ⟨names,observed⟩ ← marked (StoredRunpath.names v.format (sec.file.bytes src) (pool.file.bytes src))
        let run (ws : Words) (r : LinkedState) : Except String (PLift
            (linkedStep v (emit src ws) sec r = .ok (.yield ⟨r.fst,r.snd.push names⟩))) := do
          let ⟨kept⟩ ← sourceNames v.format src ws sec.file pool.file
          return ⟨by simp [linkedStep,hp,emit_size,fits,need,sym,kept,observed,bind,Except.bind,pure,Except.pure]⟩
        let ⟨hx⟩ ← run xs a
        let ⟨hy⟩ ← run ys b
        return ⟨(⟨a.fst,a.snd.push names⟩,⟨b.fst,b.snd.push names⟩),hx,hy,congrArg (·.push names) before.1,before.2⟩
      else
        let area : Span := ⟨sec.file.pos,sec.file.len/v.format.dynamic.size*v.format.dynamic.size⟩
        let ⟨original,_⟩ ← marked (v.format.rows src area)
        let run (ws : Words) (r : LinkedState) :
            Except String {role : PathNameRole //
              linkedStep v (emit src ws) sec r = .ok (.yield ⟨r.fst.push role,r.snd⟩) ∧
              pathRoleStrings role.pool role.rows = .ok role.strings} := do
          let ⟨rows,hrows⟩ ← qualifyFields v.format src ws area original.size
          let ⟨p,bytes⟩ ← originalSpan src ws pool.file
          let ⟨refs,observed⟩ ← marked (pathRoleStrings p rows)
          return ⟨⟨sec.file,0,[],rows,p,#[],refs,#[]⟩,by
            unfold linkedStep
            rw [if_pos live]
            simp only [hp,emit_size,fits,need,↓reduceIte,bind,Except.bind,pure,Except.pure]
            rw [if_neg sym]
            rw [show (⟨sec.file.pos,sec.file.len/v.format.dynamic.size*v.format.dynamic.size⟩ : Span) = area from rfl,hrows]
            simp only [bytes,observed],observed⟩
        let ⟨x,rx,hx⟩ ← run xs a
        let ⟨y,ry,hy⟩ ← run ys b
        let ⟨eq⟩ ← accept x.rows x.pool x.strings y.rows y.pool y.strings hx hy
        return ⟨(⟨a.fst.push x,a.snd⟩,⟨b.fst.push y,b.snd⟩),rx,ry,before.1,by
          change ((a.fst.push x).map _) = ((b.fst.push y).map _)
          simp only [Array.map_push]
          exact congr (congrArg Array.push before.2) eq⟩
  else return ⟨(a,b),by unfold linkedStep; rw [if_neg live]; rfl,by unfold linkedStep; rw [if_neg live]; rfl,before⟩

def linkedPair (src raw : ByteArray) (xs ys : Words) (v : View) (accept : LinkedAdmission force raw) :
    Except String (LinkedAnswer force src raw xs ys v) := do
  let ⟨⟨a,b⟩,rx,ry,hs,hr⟩ ← walk v.sections.toList ⟨#[],#[]⟩ ⟨#[],#[]⟩ ⟨rfl,by simp [OldRows,NewRows]⟩
  return ⟨a,b,by simpa only [Array.forIn_toList] using rx,by simpa only [Array.forIn_toList] using ry,hs,hr⟩
where
  walk (ss : List ClassView.Section) (a b : LinkedState) (invariant : note force raw a b) :
      Except String {last : LinkedState × LinkedState //
        forIn ss a (linkedStep v (emit src xs)) = .ok last.1 ∧
        forIn ss b (linkedStep v (emit src ys)) = .ok last.2 ∧ note force raw last.1 last.2} := do
    match ss with
    | [] => return ⟨(a,b),rfl,rfl,invariant⟩
    | sec::rest =>
      let ⟨⟨p,q⟩,hx,hy,next⟩ ← pairStep force src raw xs ys v accept sec a b invariant
      let ⟨last,rx,ry,done'⟩ ← walk rest p q next
      return ⟨last,by simpa only [List.forIn_cons,hx,bind,Except.bind] using rx,
        by simpa only [List.forIn_cons,hy,bind,Except.bind] using ry,done'⟩

end CacheRoles
#print axioms CacheRoles.linkedPair
