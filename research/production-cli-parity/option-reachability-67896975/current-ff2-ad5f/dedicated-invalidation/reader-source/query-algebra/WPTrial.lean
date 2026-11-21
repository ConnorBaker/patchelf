import QAudit
import Std.Do.WP.Monad
open Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Std.Do
namespace TraceReview
abbrev Plain := ReaderT ByteArray (Except String)
def forget (q : Q α) : Plain α := fun src => (q.run src).map Prod.fst
theorem forget_bind (q : Q α) (k : α → Q β) :
    forget (q >>= k) = (forget q >>= fun x => forget (k x)) := by
  funext src
  change ((thenQ q k).run src).map Prod.fst = _
  cases h : q.run src with
  | error _ => simp [forget,thenQ,h,Bind.bind,ReaderT.bind,Except.bind,Except.map]
  | ok pair =>
    cases h' : (k pair.1).run src <;>
      simp [forget,thenQ,h,h',Bind.bind,ReaderT.bind,Except.bind,Except.map,Pure.pure,Except.pure]
instance : WPMonad Q (.arg ByteArray (.except String .pure)) where
  wp q := wp (forget q)
  wp_pure a := by change wp (pure (f:=Plain) a) = _; exact WPMonad.wp_pure a
  wp_bind q k := by change wp (forget (q >>= k)) = _; rw [forget_bind,WPMonad.wp_bind]

example (s : Span) : forget (fetch s >>= fun _ => fetch s) = forget (fetch s) := rfl

-- The real requirement traversal now consumes the SDK theorem directly.
theorem requirements_cons (f : Format) (body : Span) (x : Site) (xs : List Site) :
    (x::xs).mapM (requirement f body) = (do return (← requirement f body x) :: (← xs.mapM (requirement f body))) :=
  List.mapM_cons
end TraceReview
