import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

private theorem ioErr (e : IO.Error) (k : α → IO β) :
    ((throw e : IO α) >>= k) = throw e := rfl
private theorem ioOk (x : α) (k : α → IO β) :
    ((pure x : IO α) >>= k) = k x := rfl
private theorem exErr (e : String) (k : α → Except String β) :
    ((Except.error e : Except String α) >>= k) = .error e := rfl
private theorem exOk (x : α) (k : α → Except String β) :
    ((Except.ok x : Except String α) >>= k) = k x := rfl
private theorem mapErr (e : String) (k : α → β) :
    k <$> (Except.error e : Except String α) = .error e := rfl
private theorem mapOk (x : α) (k : α → β) :
    k <$> (Except.ok x : Except String α) = .ok (k x) := rfl
attribute [local simp] ioErr ioOk exErr exOk mapErr mapOk

/-- The two earlier success branches, including the extra source view in the path branch. -/
def previous (src text : ByteArray) (tag : Nat) (tryStored reread : Bool)
    (mismatch : String) (otherwise : Unit → Except String ByteArray) : IO ByteArray := do
  let v ← IO.ofExcept (ClassView.view src)
  let stored := if tryStored then ClassView.storedStringRow v src text tag (tag == 1)
    else .error "use path command"
  match stored with
  | .error _ => IO.ofExcept (otherwise ())
  | .ok out =>
    let source ← if reread then IO.ofExcept (ClassView.view src) else pure v
    let before ← IO.ofExcept (source.stringRoles src)
    let after ← IO.ofExcept ((← IO.ofExcept (ClassView.view out)).stringRoles out)
    unless after == before.map (#[(tag,text)] ++ ·) do throw (IO.userError mismatch)
    return out

theorem same (src text : ByteArray) (tag : Nat) (tryStored reread : Bool)
    (mismatch : String) (otherwise : Unit → Except String ByteArray) :
    IO.ofExcept (prependForeignString src text tag tryStored mismatch otherwise) =
      previous src text tag tryStored reread mismatch otherwise := by
  cases h : ClassView.view src with
  | error e => simp [previous, prependForeignString, h, IO.ofExcept]
  | ok v =>
    cases tryStored with
    | false => simp [previous, prependForeignString, h, IO.ofExcept]
    | true =>
      cases w : ClassView.storedStringRow v src text tag (tag == 1) with
      | error e => simp [previous, prependForeignString, h, w, IO.ofExcept]
      | ok out =>
        cases r : v.stringRoles src with
        | error e =>
          cases reread <;> simp [previous, prependForeignString, h, w, r, IO.ofExcept]
        | ok before =>
          cases v' : ClassView.view out with
          | error e =>
            cases reread <;> simp [previous, prependForeignString, h, w, r, v', IO.ofExcept]
          | ok target =>
            cases s : target.stringRoles out with
            | error e =>
              cases reread <;> simp [previous, prependForeignString, h, w, r, v', s, IO.ofExcept]
            | ok after =>
              cases reread <;> cases eq : after == before.map (#[(tag,text)] ++ ·) <;>
                simp [previous, prependForeignString, h, w, r, v', s, eq, IO.ofExcept,
                  ClassView.need] <;> rfl

theorem readOnce (read : Except String α) (emit : α → IO Unit) (next : α → IO β) :
    (do let x ← IO.ofExcept read; emit x; let y ← IO.ofExcept read; next y) =
    (do let x ← IO.ofExcept read; emit x; next x) := by
  cases read <;> simp [IO.ofExcept]

private def previousAdd (names : List ByteArray) (initial : ByteArray)
    (step : ByteArray → ByteArray → Except String ByteArray) : IO ByteArray := do
  let mut out := initial
  for name in names do out ← IO.ofExcept (step out name)
  return out

theorem additionsInOrder (names : List ByteArray) (initial : ByteArray)
    (step : ByteArray → ByteArray → Except String ByteArray) :
    previousAdd names initial step = names.foldlM (fun out name => IO.ofExcept (step out name)) initial := by
  induction names generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    cases h : step initial x with
    | error e => simp [previousAdd, List.foldlM, h, IO.ofExcept]
    | ok y => simpa [previousAdd, List.foldlM, h, IO.ofExcept] using ih y
