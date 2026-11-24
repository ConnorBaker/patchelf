import Editor.Versions
open Editor Header Versions Acquisition
namespace VersionOptic

def eval (b : ByteArray) (x : Reading α) := x.run.run b

private theorem runBind (q : Query α) (k : α → Query β) (b : ByteArray) :
    (q >>= k).run b = (k (q.run b)).run b := by
  induction q with
  | done => rfl
  | bytes a rest ih => exact ih _

@[simp] theorem evalBind (x : Reading α) (k : α → Reading β) (b : ByteArray) :
    eval b (x >>= k) = eval b x >>= fun a => eval b (k a) := by
  simp only [eval,ExceptT.run_bind,runBind]
  cases x.run.run b <;> rfl
@[simp] theorem evalPure (v : α) : eval b (pure v) = .ok v := rfl
@[simp] theorem evalThrow (e : String) : eval b (throw e : Reading α) = .error e := rfl

@[simp] theorem okBind (v : α) (k : α → Except String β) : (Except.ok v >>= k) = k v := rfl

end VersionOptic
