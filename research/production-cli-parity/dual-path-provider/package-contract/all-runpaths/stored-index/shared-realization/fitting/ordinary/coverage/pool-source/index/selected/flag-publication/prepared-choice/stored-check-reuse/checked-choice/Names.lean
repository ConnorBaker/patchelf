import Patchelf.CLI.Flags
open Patchelf Elf ClassView MappedPathSet CLI
example (src out text : ByteArray) (source target : PathNameSource) (force : Bool) :=
  checkElected (src:=src) (source:=source) (target:=target) (text:=text) (force:=force) (out:=out)
example (src out text : ByteArray) (source : PathNameSource) (force : Bool) :=
  check (src:=src) (source:=source) (text:=text) (force:=force) (out:=out)
example (src candidate text : ByteArray) (source : PathNameSource) (force : Bool) :=
  finish (src:=src) (source:=source) (text:=text) (force:=force) (candidate:=candidate) (recover:=none)
example (src text : ByteArray) (source : Option PathNameSource) (force : Bool) (ordinary : Except String ByteArray) :=
  chooseSet (src:=src) (source:=source) (text:=text) (force:=force) (ordinary:=ordinary) (recover:=none)
