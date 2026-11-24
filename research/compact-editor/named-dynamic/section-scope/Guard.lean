import Sites
open Editor Editor.Header Editor.Dynamic Compare Previous
open private Image namedPair image Image.ss Image.dynamic Image.strtab require from Editor.Dynamic
theorem guardScope (b : ByteArray) (extra : Bool) (why : String) {v} (found : image b = .ok v) :
    (do let (d,s) ← (do namedPair (← Section.inSections b (Image.ss v)))
        require (d.base == (Image.dynamic v).base && s.base == (Image.strtab v).base && extra) why) =
    (do require ((← entryOriginal b ".dynamic".toUTF8).base == (Image.dynamic v).base &&
      (← entryOriginal b ".dynstr".toUTF8).base == (Image.strtab v).base && extra) why) := by
  rw [pair found]
  cases d : entryOriginal b ".dynamic".toUTF8 <;> cases s : entryOriginal b ".dynstr".toUTF8 <;> rfl
