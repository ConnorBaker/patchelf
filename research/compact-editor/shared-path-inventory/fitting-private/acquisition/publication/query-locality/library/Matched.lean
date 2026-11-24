import Editor.AreaQuery
import Control
open Editor.Header
open Acquisition

def transfer : Control.Query α → Query α
  | .done x => Query.done x
  | .bytes a k => Query.bytes a (fun b => transfer (k b))

theorem same_run (q : Control.Query α) (file : ByteArray) : (transfer q).run file = q.run file := by
  induction q with
  | done => rfl
  | bytes a k ih => exact ih _

theorem same_spans (q : Control.Query α) (file : ByteArray) : (transfer q).spans file = q.spans file := by
  induction q with
  | done => rfl
  | bytes a k ih => exact congrArg (a :: ·) (ih _)

theorem same_bind (q : Control.Query α) (k : α → Control.Query β) :
    transfer (Control.Query.bind q k) = (transfer q >>= fun x => transfer (k x)) := by
  induction q with
  | done => rfl
  | bytes a f ih => exact congrArg (Query.bytes a) (funext ih)
