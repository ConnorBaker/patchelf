import SuffixLaw
open Patchelf.Elf ClassView
#eval show IO Unit from do
  -- Three offsets share the first terminator. The fourth begins beyond it.
  let x := ByteArray.mk #[0xff,0x61,0,0x62,0]
  let expected := [some (ByteArray.mk #[0xff,0x61]),some (ByteArray.mk #[0x61]),some ByteArray.empty,some (ByteArray.mk #[0x62]),none]
  let actual := [0,1,2,3,x.size].map ((StringTable.mk x).lookup ·)
  unless actual == expected do throw (IO.userError "first NUL/suffix/EOF")
  let path := "$ORIGIN/b".toUTF8.push 0
  let copy := (ByteArray.mk #[13] ++ path).extract 1 (1+path.size)
  unless copy == path && (StringTable.mk copy).lookup 8 == some "b".toUTF8 do throw (IO.userError "equal-content pools")
  let separate := "$ORIGIN/a".toUTF8.push 0
  unless (StringTable.mk path).lookup 0 == some "$ORIGIN/b".toUTF8 &&
      (StringTable.mk separate).lookup 8 == some "a".toUTF8 do throw (IO.userError "distinct contents")
  IO.println "Passed first-NUL, non-UTF8, empty suffix, post-NUL and equal/unequal pools."
