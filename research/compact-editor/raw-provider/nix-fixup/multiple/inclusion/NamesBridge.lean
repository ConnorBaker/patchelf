import FittingNames
open Editor Header Dynamic FileReading Fit
open private Image Image.names Image.dynamic Image.strtab Image.active Image.pool image stringTag Row.tag Row.value
  readPath queryName require from Editor.Dynamic
set_option linter.unusedSimpArgs false
namespace OldSource
theorem got {action : Except String α} (h : action = .ok x) : (witness action).toOption = some ⟨x,h⟩ := by subst action;rfl
theorem yes {p : Prop} [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]

theorem namesAccepted {src raw path : ByteArray} {i : Nat} {g : Image}
    (room : i+raw.size ≤ src.size) (free : directoryFree src i raw.size = true)
    (fresh : image (emit src [(i,raw)]) = .ok (Fit.Local.inFile g (emit src [(i,raw)])))
    (rows : Section.rows src false = .ok tab)
    (names : Section.stringTable (src.extract 0 64) tab.2 = .ok sh)
    (dyn : namedIn (tab.2,sh.file.bytes src) ".dynamic" = .ok (Image.dynamic g))
    (str : namedIn (tab.2,sh.file.bytes src) ".dynstr" = .ok (Image.strtab g))
    (bounds : sh.file.stop ≤ src.size ∧ (Image.dynamic g).file.stop ≤ src.size ∧
      (Image.strtab g).file.stop ≤ src.size ∧ (Image.dynamic g).kind ≠ 8 ∧
      (Image.dynamic g).file.pos % (format src).width = 0 ∧
      preserves src [sh.file,(Image.dynamic g).file] [(i,raw)] = true)
    (wire : queryWords (format src) ((Image.dynamic g).file.bytes src) = .ok words)
    (order : pathRows words = ordered rev dep offset)
    (pool : (Image.strtab g).file.bytes (emit src [(i,raw)]) = bytes)
    (last : bytes[bytes.size-1]? = some 0)
    (needed : StringPool.lookup bytes dep = .ok provider) (found : StringPool.lookup bytes offset = .ok path)
    (linked : Dynamic.read (emit src [(i,raw)]) = .ok ns) :
    (FitPath.fittingNames src raw i g ns path room free fresh).isSome := by
  have window := Fit.window src [(i,raw)] (Image.strtab g).file bounds.2.2.1
  rw [pool] at window
  have row : readPath bytes words = .ok path := by
    cases rev <;> simp [readPath,order,ordered,queryName,needed,found,Except.mapError,discard,bind,Except.bind,pure,Except.pure] <;> rfl
  simp only [Dynamic.read,fresh,bind,Except.bind] at linked
  change ((Image.active g).filter (fun r => stringTag (Row.tag r)) |>.mapM (m := Except String)
    (fun r => do return (Row.tag r,← StringPool.lookup ((Image.strtab g).file.bytes (emit src [(i,raw)])) (Row.value r)))) = .ok ns at linked
  rw [pool] at linked
  rw [window] at row linked last
  have gate := And.intro last (And.intro (congrArg Except.toOption row) (congrArg Except.toOption linked))
  have owners := And.intro (Eq.refl (Image.dynamic g)) (And.intro (Eq.refl (Image.strtab g)) bounds)
  simp only [FitPath.fittingNames,got rows,got names,got dyn,got str,yes owners,got wire,yes gate,bind,Option.bind,pure]
  conv in (verified _) => rw [yes (by exact gate)]
  rfl
end OldSource
