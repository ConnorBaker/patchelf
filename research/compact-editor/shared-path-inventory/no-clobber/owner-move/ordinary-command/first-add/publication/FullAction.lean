import OneInput

open Editor
open private Command fileEdit afterInterpreterPrint from Main
open private Image image Image.has withPath from Editor.Dynamic

/-- The source may have distinct named and linked string pools. When neither path tag occurs,
    ADD and SET elect the same original readers, including the same possible errors. -/
theorem firstPathReaders (src : ByteArray) {v : Image} (original : image src = .ok v)
    (noLegacy : Image.has v 15 = false) (noNew : Image.has v 29 = false) :
    Dynamic.pathNames? src false true = Dynamic.pathNames? src true false := by
  unfold Dynamic.pathNames?
  congr 1
  funext dyn str name
  simp [original, noLegacy, noNew, bind, Except.bind]

private def firstCommand (file : String) (add force print debug : Bool) (page : Option Nat) (path : ByteArray) : Command :=
  CommandLaw.fileCommand (some file) false page (debug := debug) (keepOld := true) (force := force) (print := print)
    (path := if add then none else some path) (addition := if add then some path else none)

/-- The ordinary edit run after argv parsing, including cache removal, storage selection,
    final fixed-offset retention, the named path check and all error outcomes. -/
theorem firstPathFileEdit (file : String) (src path : ByteArray) (force print debug : Bool) (page : Option Nat) {v : Image} {names : Dynamic.Names}
    (original : image src = .ok v) (noLegacy : Image.has v 15 = false) (noNew : Image.has v 29 = false)
    (named : Dynamic.pathNames? src true false = .ok (some names))
    (legacy : names.filterMap (fun x => if x.1 == 15 then some x.2 else none) = [])
    (runpath : names.filterMap (fun x => if x.1 == 29 then some x.2 else none) = []) :
    fileEdit src (firstCommand file true force print debug page path) = fileEdit src (firstCommand file false force print debug page path) := by
  have add := (firstPathReaders src original noLegacy noNew).trans named
  simp only [beq_iff_eq] at legacy runpath
  simp [-List.getLast?_filterMap,fileEdit,firstCommand,CommandLaw.fileCommand,named,add,legacy,runpath,IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]
