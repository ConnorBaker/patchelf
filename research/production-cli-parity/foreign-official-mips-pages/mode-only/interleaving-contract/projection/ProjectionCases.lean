import RoleProjection
open Patchelf.Elf ClassView PathProjection

private def first := "libfoo.so".toUTF8
private def second := "libc.so".toUTF8
private def name := "$ORIGIN/libs".toUTF8
private def original : Refs := #[(1,first),(1,second),(15,name)]
private def selected := setPathRefs 29 none original
private def alternate : Refs := #[(1,first),(29,name),(1,second)]
private def reversed : Refs := #[(1,second),(1,first),(29,name)]
private def accepts (ys : Refs) := (checkPathRoleRequest [original] [ys] (some (29,name)) []).isOk
#guard accepts selected == true
#guard accepts alternate == true
#guard (alternate == selected) == false
#guard accepts reversed == false
-- Two source path occurrences are retained by the stationary action.
#guard (checkPathRoleRequest [#[(15,name),(29,name)]]
    [setPathRefs 29 none #[(15,name),(29,name)]] (some (29,name)) []).isOk == false
-- An absent role cannot produce a requested nonempty path by retagging.
#guard (checkPathRoleRequest [#[]] [setPathRefs 29 none #[]] (some (29,name)) []).isOk == false
