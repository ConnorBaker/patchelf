# Replacing a versioned dependency while retaining two index bytes

Both edited libraries run with all four original exported 16-bit values intact. Replacing the dependency switches the call from 17 to 53. Changing SONAME leaves the call returning 17 and glibc recognizes the requested name as the handle of the loaded client. The earlier resident chooser refused both requests. [GNU package](../packages.py) · [Full measurements](result.json)

| Ordinary command | Active dependency and version index | SONAME index | API_1 auxiliary name index | Mapped pool bytes | File bytes | Process words, dependency / SONAME / version / path |
|---|---:|---:|---:|---:|---:|---|
| Original | 377 | 387 | 397 | 435 | 68,360 | 377, 387, 377, 403 |
| Upstream replace dependency | 435 | 387 | 397 | 448 | 132,913 | 435, 387, 435, 403 |
| Congruent extension, replace | 65,913 | 387 | 397 | 65,926 | 262,982 | 377, 387, 377, 403 |
| Upstream set SONAME | 377 | 435 | 397 | 448 | 132,913 | 377, 435, 377, 403 |
| Congruent extension, set SONAME | 377 | 65,923 | 397 | 65,936 | 262,992 | 377, 387, 377, 403 |
| Compact pool first, set SONAME | 377 | 387 | 435 | 441 | 68,360 | 377, 387, 377, 403 |

We ran these two commands and their joint argv on four natives with and without the keep-old flag and with and without printing the old name, 48 invocations. Adding the print produced its expected original name and identical final bytes, or the same error and unchanged sentinel, mode and mtime. The Lean alternatives retain the old keep-flag refusal on this source. Fresh named, section-linked and PT_DYNAMIC/PT_LOAD readings agreed with readelf and each CLI's three prints. A separately relocated client returned 53, failed with the provider withdrawn, failed with only an API_2 provider, and returned 53 after restoring API_1. [Exact commands and checks](check.py)

## Which original resource produces the requested meaning?

The extension first retains the ordinary resident writer's choice. On an unflagged failed assignment, it tries the next index after the pool at the old residue modulo successive powers of 256. Every candidate's actual field-width encoding must preserve all registered bytes. It can then pad with zeros, append the terminated spelling, and use the existing licensed choice, ordinary placement, object check and final role readings. Here the eight-byte dependency and four-byte GNU version-provider field both permit index 65,913. A source index, sufficient capacity and NUL-free spelling imply the requested lookup, residue, size bound and retention of every original lookup using the existing StringPool laws. The complete file also needs representable fields, admissible loader mappings and the existing directory, reference, original storage and cache conditions. [Extension](growth.patch) · [Resource implication](Offer.lean)

The compact trial first writes the requested spelling at the original index in a separate pool. It reassigns each displaced elected name to an admissible spelling or appends it, verifies the encoded words and asks the ordinary placer for a fresh location. For SONAME the new spelling displaces the beginning of API_1. The **value** of the auxiliary version's index is free, while its spelling is required. Index 435 realizes it in a 441-byte pool. The dependency replacement falls back to congruent extension. The compound command with distinct requested dependency and SONAME produces a 65,926-byte pool, compared with 131,462 bytes under extension alone. [Compact trial](compact.patch) · [Result by phase](result.json)

One original file's worth of additional pool is the experimental search budget. The residue search covers only some arrangements of arbitrary sparse watched bytes, although it checks every proposed encoded word. The compact trial considers the first conflicting operand, requires an expansion and chooses before placement. Another anchor, repacking or trying again after a later placement failure could admit more sources. The prior resident source constructor still declines this file. The resource implication covers the pool and its reader. A general original-resource-to-public-file theorem for these new layouts remains open. [Prior constructor and scope](../Source.lean)

## An independent falsifier for the lower bound

For a shared pool, suppose the **active** dependency and SONAME indices have residues 377 and 387 modulo 65,536. The editor's real terminated lookups for libanswer.so and client.so then imply at least 65,926 bytes. With a smaller pool the two starts must be 377 and 387. One spelling demands 's' and the other 'c' at byte 387. Moving only the pool preserves the contradiction. The public Lean statement derives the required extents and bytes from the two lookup equations. Lean core's array lemmas and omega suffice. Mathlib supplies Nat.modEq_iff_exists_eq_add for the general modular formulation. [Proof](Bound.lean) · [Mathlib](https://github.com/leanprover-community/mathlib4/blob/25af27fb7/Mathlib/Data/Nat/ModEq.lean#L303-L355)

The original process alone permits a **445-byte** alternative. The editor's moveTable with identity payload moved DYNAMIC from file offset 65,168 to 64,832 and left the original addresses readable. Applying the compact dependency replacement to this intermediate kept the 68,360-byte file size. Fresh active dependency/version index 377 and SONAME index **435** gave the correct spellings, yet the running SONAME subscriber still returned **387**, and the new provider returned 53. The actual original-to-final keepDynamicObjects rejected that layout. Its six original entries (three DYNAMIC objects in two symbol tables) disappeared from the newly elected range. Both single-operation alternatives in the table retained all six. Checking each stage only against its own input would silently lose the original membership obligation. No global lower bound over ELF layouts with different active rows is claimed. [Original-to-final object comparison](Detached.lean) · [Executable control](replay.py)

## Measured cost

| Policy on 5738d9a6c plus the resident patch | Ordinary Lean | Ordinary plus same 33 proof roots |
|---|---:|---:|
| Resident | 4,142 | 7,093 |
| Extend at compatible residue | 4,166 | 7,117 |
| Compact pool first, then extend | 4,198 | 7,149 |

Each trial adapts the same existing proof at unchanged source length and statement. The extension exposes its helper to simplification, and the compact branch reduces the returned tuple. [Extension proof change](growth-proof.patch) · [Compact proof change](compact.patch) Adapter and Lake sources remain at 120 and 18 lines. The separate comparison proof covers every successful resident Dynamic.edit for arbitrary input, request, page option and keep flag with identical resulting bytes. It takes the previous realize from its actual pinned source. It establishes no universal inclusion of the extension-only trial in the compact trial. Counts exclude the experimental comparison, pool bounds, fixtures and replay driver. The compact trial adds 56 ordinary lines and up to 194,622 file bytes on this dependency case. The 441-byte SONAME outcome and the stricter DYNAMIC membership requirement are the grounds for further design work. [Original cost and candidate](../README.md) · [All-input resident comparison](inclusion.tail) · [Comparison builder](include.py)

Run `python3 -B replay.py` here with the pinned Lean 4.36.0-rc2 SDK and GNU AArch64 host toolchain. It rebuilds from Git, checks the 33 existing roots, inclusion and resource laws, and replays the package and detached-table control. The reference uses the three C++ source files at 2b4b49d36b62690860414dd127f567be4f1f3208. [Digests](result.json) · [Upstream source](https://github.com/NixOS/patchelf/tree/2b4b49d36b62690860414dd127f567be4f1f3208/src)
