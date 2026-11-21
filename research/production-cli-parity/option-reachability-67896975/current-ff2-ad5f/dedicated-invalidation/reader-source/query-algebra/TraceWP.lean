import QAudit
import Std.Do.WP.Monad
open Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Std.Do
namespace TraceReview.Accumulate
abbrev Logged := ReaderT ByteArray (StateT (List Span) (Except String))
def logged (q : Q α) : Logged α := fun src prior =>
  (q.run src).map (fun (a,trace) => (a,prior++trace))
theorem recovers (q : Q α) : logged q src [] = q.run src := by
  cases h : q.run src <;> simp [logged,h,Except.map]
theorem logged_bind (q : Q α) (k : α → Q β) :
    logged (q >>= k) = (logged q >>= fun x => logged (k x)) := by
  funext src prior
  change ((thenQ q k).run src).map _ = _
  cases h : q.run src with
  | error _ => simp [logged,thenQ,h,Bind.bind,ReaderT.bind,StateT.bind,Except.bind,Except.map]
  | ok pair =>
    cases h' : (k pair.1).run src <;> simp [logged,thenQ,h,h',Bind.bind,ReaderT.bind,StateT.bind,
      Except.bind,Except.map,Pure.pure,Except.pure,List.append_assoc]
local instance : WPMonad Q (.arg ByteArray (.arg (List Span) (.except String .pure))) where
  wp q := wp (logged q)
  wp_pure a := by simp only [show logged (pure a) = pure (f:=Logged) a from by funext src prior; simp [logged,give,Pure.pure,ReaderT.pure,StateT.pure,Except.pure,Except.map],WPMonad.wp_pure]
  wp_bind q k := by change wp (logged (q >>= k)) = _; rw [logged_bind,WPMonad.wp_bind]
end TraceReview.Accumulate
