import Editor.StringPool

/-- Concrete guards complement the quantified comparison with independently named outcomes. -/
private def check (bytes : Array UInt8) (i : Nat) (expected : Option (Array UInt8)) : Bool :=
  match Editor.StringPool.lookup ⟨bytes⟩ i, expected with
  | .ok found, some wanted => found.data == wanted
  | .error msg, none => msg == "invalid string-table reference"
  | _, _ => false

#guard check #[255, 65, 0, 0, 66] 0 (some #[255, 65])
#guard check #[255, 65, 0, 0, 66] 1 (some #[65])
#guard check #[255, 65, 0, 0, 66] 2 (some #[])
#guard check #[255, 65, 0, 0, 66] 3 (some #[])
#guard check #[255, 65, 0, 0, 66] 4 none
#guard check #[255, 65, 0, 0, 66] 5 none
#guard check #[255, 65, 0, 0, 66] (2^100) none
#guard check #[] 0 none
