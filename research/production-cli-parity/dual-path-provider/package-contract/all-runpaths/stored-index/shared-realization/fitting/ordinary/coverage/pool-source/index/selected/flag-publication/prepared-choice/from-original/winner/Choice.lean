import FinalEarlier
open Patchelf Elf CLI Moved.Publication
namespace Winner
abbrev Prepared := ByteArray × Option ByteArray

abbrev selected (a : FlagArgs) (o : Options) (s : ByteArray) (p : ParsedElf) (last : Prepared) : IO Prepared :=
  chooseWith a o s p pure (pure last)

def Commits (data : IO Prepared) (work : IO Unit) (commit : Prepared → IO Unit)
    (P : Prepared → Prop) (w : Void IO.RealWorld) : Prop :=
  ∃ pair u, data w = .ok pair u ∧ P pair ∧ work w = commit pair u

private theorem lifted (x : IO α) (w : Void IO.RealWorld) (k : Except IO.Error α → IO β) :
    ((liftM x.toBaseIO : IO (Except IO.Error α)) >>= k) w = k (outcome (x w)).1 (outcome (x w)).2 := by
  change EST.bind (BaseIO.toEIO (EIO.toBaseIO x)) k w = _
  cases h : x w <;> simp only [EST.bind,BaseIO.toEIO,EIO.toBaseIO,h,outcome] <;> rfl

private theorem terminal (a : FlagArgs) (o : Options) (path : System.FilePath) (s : ByteArray)
    (p : ParsedElf) (prior : Bool) (last : Prepared) (w : Void IO.RealWorld) (P : Prepared → Prop)
    (fallback : P last)
    (guarded : ∀ x y, (if prior then pathOrNeededBytes a o s x else pathBytes a o s x) = .ok y → P y) :
    Commits (ordinaryWith a o s p prior pure (pure last))
      (ordinaryWith a o s p prior (commitPrepared a o path s) (commitPrepared a o path s last)) (commitPrepared a o path s) P w := by
  unfold Commits ordinaryWith
  simp only [lifted]
  cases (outcome (ordinaryPathBody a o s false p w)).1 with
  | error => exact ⟨last,_,rfl,fallback,rfl⟩
  | ok x =>
    dsimp only
    cases h : (if prior then pathOrNeededBytes a o s x else pathBytes a o s x) with
    | error => exact ⟨last,_,rfl,fallback,rfl⟩
    | ok pair => exact ⟨pair,_,rfl,guarded x pair h,rfl⟩

theorem chooser (a : FlagArgs) (o : Options) (path : System.FilePath) (s : ByteArray) (p : ParsedElf)
    (last : Prepared) (w : Void IO.RealWorld) (P : Prepared → Prop) (fallback : P last)
    (full : ∀ x y, pathOrNeededBytes a o s x = .ok y → P y)
    (narrow : ∀ x y, pathBytes a o s x = .ok y → P y) :
    Commits (selected a o s p last) (earlierActions a o path s p (commitPrepared a o path s last))
      (commitPrepared a o path s) P w := by
  unfold Commits selected earlierActions chooseWith
  simp only [trying]
  cases (outcome (preferredPathOutput a o s w)).1.toOption with
  | none => exact terminal a o path s p false last _ P fallback narrow
  | some x =>
    dsimp only
    cases h : pathOrNeededBytes a o s x with
    | error => exact terminal a o path s p true last _ P fallback full
    | ok pair => exact ⟨pair,_,rfl,full x pair h,rfl⟩
end Winner
