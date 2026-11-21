# Grouped REMOVE / REPLACE / ADD through two real restart readers

The exact c5b full and stripped `foo → bar` ADD outputs from `2dcaf38d2`
are inputs, not outputs of this test. Both start with ordered dependencies
`[bar, foo, libc]` at the original compiled address and current PT_DYNAMIC.
Eight grouped argv combinations are applied separately to each, with an
existing 0640 destination sentinel. The source never changes.

The requested equation follows upstream's actual caller order (patchelf.cc
2487–2489): `sortedDistinct(add) ++ map(replace, filter(not removed, old))`.
REMOVE acts on old names before replacement; an absent original replacement
key is ignored. Reversing the triple's argv order produces identical bytes
(or the same refusal), not a sequential shell interpretation.

| Actual execution | Correct success | Incorrect success | Refusal / abort |
| --- | ---: | ---: | ---: |
| c5b native | 2 | 10 | 4 |
| a75 actual Main VM | 8 | 4 | 4 |
| pinned upstream native | 2 | 10 | 4 |

All successful current PT_DYNAMIC readings satisfy the requested equation.
Every incorrect success has the wrong original compiled-address reading;
72 actual stock client runs (lazy/eager) exit 0 but print those differences.
a75 fixes all eight ADD-free grouped REMOVE+REPLACE cases, including absent
and conflicting original names. Its four successful full-input ADD groups
still print stale `[bar,foo,libc]`, e.g. REMOVE foo + ADD foo should print
`[foo,bar,libc]` in both places. The same four stripped groups refuse with
`insertion splits existing backing` and preserve the sentinel. c5b likewise
refuses there. Upstream instead aborts on the four full ADD groups and retains
the sentinel; its stripped ADD groups publish wrong compiled readings.

The source discriminator is actual a75 Flags.lean: the dependency edit is
supplied only by `if !paths && added.isEmpty then some (.request [] libs
 a.replacements) else none`. A general ordered action already expresses the
whole request; ADD-containing dispatch must also derive its source resources
and both retained readings. Merely widening that guard is not established as
a sufficient repair here. No product change, native build, universal theorem
or cache-domain expansion is claimed. These are the same cache-free fixture
sources; this packet does not certify every GNU-version/relocation observer.

## Reproduce

Run `recover.py REPO EMPTY_LAB` to extract the four existing small inputs and
normal case70 readers (input hashes are in manifest.json). Copy replay.py and
the executable vm-cli into LAB. Place the authenticated cached c5b binary at
LAB/native and the existing fingerprinted i386 qemu/loader/libc tree at
LAB/kit. The pinned upstream archive path is the same as the native suite.
Run `python3 LAB/replay.py c5b` and `... upstream`. For a75, supply its coherent
compiler tier using LEAN_PATH and Lean4.29.1 executable using LEAN_BIN, then
run `python3 LAB/replay.py a75`. Each mode needs a fresh out-MODE directory.
The portable vm-cli differs from the recorded as-run adapter only by those
explicit tool/import parameters; manifest.json retains the actual launch.

The static reader is the unchanged checked-in case70 reader. Both actual C
observers are also executed by the stock loader with lazy/eager binding;
loader exit 0 is kept separate from the printed dependency lists. All editor
and runtime digests, source hashes, statuses, stdout/stderr and sentinel checks
are retained in the two JSON records. No cross compiler, network, new fixture
blob or changed output-layout oracle is required.
