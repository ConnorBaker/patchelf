import Patchelf.Elf.ClassSoname
open Patchelf.Elf ClassView

-- An earlier suffix at 1 and a later whole entry at 5 denote the same text.
private def both : StringTable := ⟨⟨#[100,115,111,0,0,115,111,0]⟩⟩
private def suffixOnly : StringTable := ⟨⟨#[100,115,111,0]⟩⟩
#guard (storedSuffix both "so".toUTF8).map Subtype.val == some 1
#guard storedStringIndex both "so".toUTF8 14 == some 5
#guard storedStringIndex suffixOnly "so".toUTF8 14 == some 1
#guard (storedStringIndex suffixOnly "so".toUTF8 1).isNone
#guard (storedStringIndex ⟨"dso".toUTF8⟩ "so".toUTF8 14).isNone
