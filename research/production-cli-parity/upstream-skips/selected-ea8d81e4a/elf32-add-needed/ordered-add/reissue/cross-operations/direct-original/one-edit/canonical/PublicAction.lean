import Former
import TaggedLaws
open Patchelf Elf StoredNeeded ClassView OrderedAdd
namespace Patchelf.CLI

theorem tagged_source (src out : ByteArray) (e : DependencyEdit) :
    keepDependencyRoles src out e = former_keepDependencyRoles src out e.tagged := rfl

theorem both_source (src out : ByteArray) (q : Span) (e : DependencyEdit) :
    checkDependencyRoles src out q e = former_checkDependencyRoles src out q e e.tagged := rfl

theorem dependencyRequest_command (src out : ByteArray) (q : Span) (a : FlagArgs) :
    let e := DependencyEdit.request (a.byteStrings "--add-needed") (a.byteStrings "--remove-needed") a.replacements
    checkDependencyRequest src out q a e = former_checkDependencyRequest src out q a e := by
  dsimp only
  unfold checkDependencyRequest former_checkDependencyRequest
  rw [both_source, show (DependencyEdit.request (a.byteStrings "--add-needed") (a.byteStrings "--remove-needed")
    a.replacements).tagged = _ from funext (DependencyEdit.request_tagged _ _ _)]
  rfl

theorem direct_compatible (src : ByteArray) (libs : List ByteArray) :
    directDependencyRewrite src libs = former_directDependencyRewrite src libs := by
  unfold directDependencyRewrite former_directDependencyRewrite
  simp only [both_source, show (DependencyEdit.request [] libs []).tagged = _ from funext (DependencyEdit.removal_tagged _)]

theorem cache_compatible (src removed : ByteArray) (libs : List ByteArray) (name : ByteArray) :
    cachedStoredAddition src removed libs name = former_cachedStoredAddition src removed libs name := by
  unfold cachedStoredAddition former_cachedStoredAddition
  simp only [tagged_source, show (DependencyEdit.request [name] libs []).tagged = _ from funext (DependencyEdit.unrenamed_tagged _ _)]
  rfl

end Patchelf.CLI
#print axioms Patchelf.CLI.dependencyRequest_command
