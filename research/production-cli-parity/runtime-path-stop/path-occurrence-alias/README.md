# Equal path meanings can diverge under two upstream commands

Two one-byte changes distinguish ordinary patchelf compatibility from the canonical operation that requests one effective search path. The test executable needs a shared library. Three providers return 35, 88 and 73. Each input starts with RUNPATH `$ORIGIN/one`, RPATH `$ORIGIN/two`, and the same SONAME `e`. All four execute provider 35. The production Lean reader returns equal linked and loaded path strings and symbol-name observations within each pair. [Native source builder](replay.py) · [Actual Lean reader and sharing query](Compare.lean).

| Single source difference | Disjoint source | Shared source |
| --- | --- | --- |
| Active SONAME reference | The text `e` uses the last letter of another name. | The identical text uses the last letter of the original RUNPATH. |
| Ignored DYNAMIC record | A slot after the first NULL has tag zero. | That same slot has tag NEEDED. The stored value and every active record are identical. |

Run ordinary `--set-rpath '$ORIGIN/new'`, reopen its output, then run `--force-rpath --set-rpath '$ORIGIN/new'`. Pinned upstream and the eff4ee60 comparison agree at every step.

| Observation | Disjoint | Shared |
| --- | --- | --- |
| Provider after first SET | 73 | 73 |
| Secondary RPATH after first SET | `$ORIGIN/two` | `$ORIGIN/new` |
| Printed path after force and repeat SET | `$ORIGIN/two` | `$ORIGIN/new` |
| Provider after force and repeat SET | **88** | **73** |

Upstream elects the last live occurrence of each path tag. On this short replacement, a string reference sharing the selected terminator causes a new reference to be installed in both elected entries. Its sharing scan includes physical rows past the active terminator. On the second request it converts the RUNPATH tag before the identical-text early return. The surviving last RPATH now determines the next provider. The existing Lean compatibility predicate independently returns false/true on the disjoint/shared pairs. [Upstream command](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1837) · [Upstream sharing scan](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2917) · [Actual outputs](results.json).

**Design consequence.** A deterministic command on the current path-name meaning alone cannot reproduce these ordinary upstream outcomes. In the second pair even the complete active DYNAMIC bytes agree. The compatibility interpreter needs a source-derived fact about whether the other occurrence changes. These pairs distinguish two values of that fact. They do not prove that one bit suffices for all commands. Canonical path replacement retains a distinct contract on the same files. Declaring all post-NULL bytes part of the meaning of ELF would obscure which particular compatibility consumer reads them. [Related factorization law](../../../lean-api-audits/rename-designation-factorization/Designation.lean).

To replay on native Linux/AArch64, run `python3 replay.py UPSTREAM_EDITOR EFF4_EDITOR EMPTY_DIRECTORY` with absolute executable paths. With the eff4 Lean library and Cli on LEAN_PATH, run `lean --run Compare.lean DIRECTORY` on the generated files.
