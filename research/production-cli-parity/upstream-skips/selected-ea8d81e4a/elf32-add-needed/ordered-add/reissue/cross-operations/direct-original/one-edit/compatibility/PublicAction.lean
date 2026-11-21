import Former
import TaggedLaws
open Patchelf Elf StoredNeeded ClassView OrderedAdd
namespace Patchelf.CLI

theorem dependencyRequest_compatible (src out : ByteArray) (q : Span) (a : FlagArgs)
    (e : DependencyEdit) : checkDependencyRequest src out q a e = former_checkDependencyRequest src out q a e := by
  unfold checkDependencyRequest former_checkDependencyRequest
  rw [show (DependencyEdit.request (a.byteStrings "--add-needed") (a.byteStrings "--remove-needed")
    a.replacements).tagged = _ from funext (DependencyEdit.request_tagged _ _ _)]
  rfl

theorem dependencyRequest_command (src out : ByteArray) (q : Span) (a : FlagArgs) :
    let e := DependencyEdit.request (a.byteStrings "--add-needed") (a.byteStrings "--remove-needed") a.replacements
    checkDependencyRequest src out q a e e.tagged = former_checkDependencyRequest src out q a e :=
  dependencyRequest_compatible .. 

theorem direct_compatible (src : ByteArray) (libs : List ByteArray) :
    directDependencyRewrite src libs = former_directDependencyRewrite src libs := by
  unfold directDependencyRewrite former_directDependencyRewrite
  rw [show (DependencyEdit.request [] libs []).tagged = _ from funext (DependencyEdit.removal_tagged _)]

theorem cache_compatible (src removed : ByteArray) (libs : List ByteArray) (name : ByteArray) :
    cachedStoredAddition src removed libs name = former_cachedStoredAddition src removed libs name := by
  unfold cachedStoredAddition former_cachedStoredAddition
  rw [show (DependencyEdit.request [name] libs []).tagged = _ from funext (DependencyEdit.unrenamed_tagged _ _)]
  rfl

end Patchelf.CLI
#print axioms Patchelf.CLI.dependencyRequest_command
