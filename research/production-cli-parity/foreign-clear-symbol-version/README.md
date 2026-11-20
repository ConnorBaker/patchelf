# Class/endian-independent clear-symbol-version

Remote `NixOS/patchelf` master still advertises
`2b4b49d36b62690860414dd127f567be4f1f3208` (2026-11-20 12:53 UTC).
There is no advertised branch named `unstable`; this does not identify a
Nixpkgs package alias. All advertised heads are in [result.json](result.json).
The current difference is coverage/applicability, not drift from that master.

The source-bound `ffeeac40` suite has **65 upstream passes and nine skips**,
plus **80 local passes and one skip**. The nine upstream skips remain the four
x86 header/strip cases, short-first-segment, two MIPS cases, large-page-dynamic,
and verdef-relocate. Their supplemental architecture runs are recorded
[separately](../needed-owner-integration/host-skips/README.md); their earlier
source-specific results are not silently transferred here. There is **no use
of `--clear-symbol-version` anywhere in the pinned upstream tests**. In
contrast, its `add-debug-tag.sh` only edits the host-built `libsimple.so`.
Passing that test does not establish the operation on ARMhf or s390x.

On both real Debian libz inputs, `ffee` refuses `--clear-symbol-version malloc`
with `not64Bit` or `notLittleEndian`. Upstream succeeds: the selected original
`malloc` version word becomes `VER_NDX_GLOBAL=1`. Both inputs also expose the
same foreign applicability gap for `--add-debug-tag`, which is not implemented
by this change. The old failures, exact source/tool hashes and new observations
are in [observations.json.gz](observations.json.gz).

## Actual operation and scope

`f35d88cb` adds [the shared writer](../../../lean/Patchelf/Elf/ClassSymbolVersions.lean).
It selects the named `.dynsym`, `.dynstr`, and `.gnu.version`, exactly the
[upstream command's declaration scope](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2809).
The original symbol-name byte strings select all matching ordinals, including
duplicates. The class-indexed symbol schema reads `st_name`; the same format's
byte significance encodes the selected two-byte version word. The actual
`StoredNeeded` byte-assignment implementation writes those words. An original
source license retains headers, other sections/program payloads, and all
unselected version slots, permitting equal-value overlaps.

Both the existing typed ordinary action and the new fixed class/endian action
consume this one implementation. The old little-endian clear loop is retired
from `CLI.Maps`; its String API remains a small compatibility wrapper. Raw
argv and `@file` names use the existing byte acquisition, distinguishing raw
FF from U+FFFD and preserving counted bytes after NUL. Ordinary action order
remains after dependency edits and before NODEFLIB, matching upstream.
Foreign combinations outside the fixed-action dispatcher are not all enabled
by this change. The legacy subcommand is not migrated here.

The actual joined native source `22b56f39`, executable SHA-256
`b47c3efaca83dddddcfe18a6a6bf16decf0c23761d80fabc926a283865d0b8da`,
passed **84 focused ordinary commands** (candidate and upstream) and **12 loaded
ARMhf/s390x clients**. These include selected, absent, already-global,
duplicate, raw-byte, `@file`, embedded-NUL, empty-name, hidden-bit,
count-mismatch, true/equal opaque overlap and independent linked/runtime
version-table controls. Every successful candidate preserves all bytes outside
the selected halfwords and is byte-identical on repetition. Refusals retain
the existing destination sentinel and all commands preserve the input file.
No full suite was rerun by this packet. The native AArch64 split-table fixture
still refuses the existing PT_LOAD containment validation; the two foreign
split fixtures succeed, changing the linked word while the separately elected
runtime version words remain unchanged. All split-source and edited guests
load and return the expected zlib version. This is not runtime-wide clearing
of every same-spelled symbol in independently elected views.

## Retained-object counterexample and correction

**22b is not accepted as a complete preservation result.** Root found a genuine
exported two-byte `second_need` object occupying the selected version word:
normal clear changes that object's value 3→1 while the callable result stays35.
Moving the object to an adjacent unchanged version word distinguishes a real
conflict from a blanket section exclusion. A separate runtime-only OBJECT,
with nominal symbols marked FUNC, defeats a nominal-only object frame too.

`f753df9c` adds the existing `objectLocationsWith` source acquisition to the pure
writer's resource list, including object bytes declared inside `.gnu.version`.
It acquires them only after nonempty selected words; absent-name identity
remains independent of these extra roles. The actual lower writer refuses the
nominal conflicting object and accepts the adjacent and absent controls.
It intentionally does not claim protection of runtime-only objects. The joined
caller owner separately reuses the existing elected runtime object observation;
that successor needs its own executable and replay. Root also constructed an
alternative which moves the object's symbol declarations to an existing equal
value, retaining the value while changing its address. Thus the fixed-layout
refusal is a realization limit, not an ELF impossibility or a demand to freeze
all addresses. No general object movement is added here.

The original operation grows the complete Main cone from103/28,860 physical
lines to104/28,906 (+46). The nominal-object resource makes it104/28,915 (+55).
`ClassObjects` was already in the actual Main cone. Six source-reverse modules
through Main strictly compile against the consistent `ffee` parent, including
the raw parser, new lower module, Maps, RenameNames, Flags and Main. This is
additional supported behavior, not a whole-concision saving. Source-useful
proof and final runtime-object integration receipts are separate from the
numeric field/control evidence in this packet.

## Replay

Supply existing source fixtures and tools explicitly. The original foreign
package identities are documented [here](../foreign-soname/ordinary/README.md).
The existing ARM guest explicitly dlopens its supplied path; the s390x client
links libz and checks its returned version. The replay stages each DSO under
`libz.so.1`, disables the loader cache and reuses these client executables.

```sh
python3 replay.py --candidate /path/to/frozen --upstream /path/to/pinned-cpp \
  --arm /path/to/arm-libz.so --s390x /path/to/s390x-libz.so \
  --native /path/to/aarch64-libz.so --out /new/results \
  --guest-root /path/to/guest-bundle --arm-client /path/to/lookup-arm \
  --s390x-client /path/to/zlib-client
```

The replay is deliberately specific about expected profile refusals. It does
not authorize ignoring the retained-object counters or treating these native
library calls as whole ABI/loader equivalence. The earlier failed draft runner
misclassified the native split-table refusal; its record is retained outside
the successful corpus. No timing conclusion is drawn.

## Final checked-caller rebind

The exact joined native `8d12764b3c2f11716b91f5e4a33b1c18f4c1d934`
(SHA-256 `1bce22c4d5e7ed72e59e8cc82ac6f450555e4c94a4df354e981285f5e2f4c8e9`)
repeats all **84 ordinary commands and 12 loaded clients** successfully.
All84 original fixture hashes, statuses and output hashes match the22b corpus;
the later retained-object counters remain separate cases rather than silently
changing this corpus. Its pure version core is exactly f753. The caller adds
the original/fresh elected runtime-object and import checks; its independent
object/compound controls belong to the join owner's receipt. See
[joined-8d.json](joined-8d.json) and
[original observed commands](joined-8d-observations.json.gz).

The [source law](../foreign-clear-version/source-law/README.md) separately proves
useful pure computation from original named-table acquisition, original
resources and their license: actual selected Format.read=1, all unselected
halfwords and every registered object file span retained, and absent/empty
identities. It does not assume a target read/check. Its exact8d artifact rebind
is owned by the same proof team. A whole normal-command source-useful theorem
for every later runtime gate is not supplied by these pure laws or native
controls.
