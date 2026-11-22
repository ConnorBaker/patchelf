# Replacing two dependency names at one index

The [selected grouped construction](shared-occurrences/README.md) extends the original single-occurrence result below. Its [shared file proof](shared-occurrences/common-read/README.md) also covers partial assignments within a name or an encoded index.

A package asks to replace two names and to retain the values read by two declared ELF objects. One NEEDED operand is read against two different tables. The old runtime name is `libboth.so` and the section-linked name is `libother.so`. The requested names append `:x` in each view. The package observes the low byte of that operand, which is 200. A single new index must satisfy both name readings and still encode 200 in that byte. The meaning says nothing about which index to choose. The ordinary shell command has no object subscriptions. [Original GNU inputs and shared-index cases](../../../../native.py) · [Registered public caller](../../../FileRun.lean)

For this source, 224 already spells both wanted names but changes the enrolled byte. Index 456 has the required low byte and already spells the requested runtime name. The associated DYNAMIC section's `sh_link` selects a separate table. Its 14-byte window starting at 456 can accommodate `libother.so:x` and its NUL. The proposed edit changes those two physical spans. A retained string at a fixed index reads bytes through the first NUL, so it can share a written span exactly where the bytes it reads stay equal. ELF permits repeated strings, references to suffixes, and unreferenced strings. The section's numeric link determines which byte array supplies its names. [ELF string table](https://gabi.xinuos.com/elf/04-strtab.html) · [ELF section header links, table 3.4](https://gabi.xinuos.com/elf/03-sheader.html#the-sh-link-and-sh-info-fields) · [Source and independent observation of the proposed bytes](../missing-spelling.py)

Varying the original RUNPATH index changes exactly what the package asks to retain. Its runtime and linked interpretations are independently reopened in each source and proposed file. All 18 originals and all 18 proposed outputs invoke the fixture's private provider successfully on AArch64 glibc. The provider exit alone cannot determine whether the linked RUNPATH survived. [Replay](overlap.py)

| Source linked RUNPATH | Proposed reading | Number of cases where both path readings survive |
| --- | --- | ---: |
| Original index 200 | Original name | 1 of 1 |
| Empty at any of indices 456 through 468 | Nonempty suffix of `libother.so:x` | 0 of 13 |
| Empty at index 469 or 470 | Empty | 2 of 2 |
| Existing `:x` at 467 | `:x` | 1 of 1 |
| Existing `:y` at 467 | `:x` | 0 of 1 |

The earlier registered editor at `72e1b44db` refused all 18 inputs. This comparison supplies independent expected outcomes for an implementation. It distinguishes a rule that preserves bytes equal on the overlap from both compulsory disjointness and unrestricted use of zero bytes. Upstream master first chooses the named dynamic string section. Its replacement code can reuse suffixes or append a new string. The extra linked-table and registered-object observations here are package requirements. [Original editor](../README.md) · [Upstream implementation at 2b4b49d36](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2000-L2067)

## What the commands publish

On the strict original, upstream master, the ordinary Lean shell command and the Lean file action with both object subscriptions all run the relocated provider. They yield three different files.

| Command | Runtime NEEDED | Section-linked NEEDED | Values of original path and dependency objects |
| --- | --- | --- | --- |
| Upstream master | `libboth.so:x` | Index outside the linked table | 200, 32 |
| Ordinary Lean shell | `libboth.so:x` | `libother.so:x` | 200, 224 |
| Lean with both object subscriptions | `libboth.so:x` | `libother.so:x` | 200, 200 |

The selected source changes the registered dispatcher, the shared string-table selector and the private spelling construction. The native shell is distinct from the registered public entry used by the package. In the 18 registered commands, the four permitted placements produced exactly the proposal's entire byte array. All 14 incompatible placements preserved the original file and the destination sentinel. The new route retains the existing stored case when the original has an adequate common index. A cache-bearing file uses its existing removal and occurrence-transport route. [Implementation](product.patch) · [All registered inputs, proposed and actual outputs](overlap.jsonl) · [Ordinary shell comparison](upstream.py) · [Native results](upstream.log)

Changing another section's declared string table tests which consumers have been elected. A weak DYNSYM name at offset 457 changes even when the default replacement check and validator accept the proposal. A version requirement's auxiliary name at 457 changes the section reader while its mapped counterpart stays fixed. At the terminating NUL, both independent name readings survive. The trial conservatively refuses all six multi-owner inputs, including the equal-NUL cases. Two of the six also have overlapping declared sections and fail the default validity check on their originals. The exclusive-section requirement is a supported placement profile. It supplies no general guarantee about all bytes a loaded program can access. [Actual section and mapped readers](controls/Observe.lean) · [Originals, proposals, registered outputs, and readelf comparison](controls/owners.jsonl) · [Replay](controls/owners.py)

## Original-file implication and delivery

The qualified package action starts with an ordinary file, normalized substitutions, object subscriptions and a destination. On its supported inputs the computation returns a file and proves four facts about running the actual readers on it. It passes typed validation, reads the wanted dependency and version requirements, re-elects the requested and retained path and symbol names, and reopens the subscribed objects with their original values. The runtime cache reader returns absence. Given a successful original file read, the registered file action reaches `commitPrepared` with exactly those bytes. Filesystem write or mode-setting errors can still propagate. The complete `runFlags` invocation was separately executed on the GNU inputs. [Public source theorem and limitations](publication/README.md) · [Occurrence-level name and version proof](request/README.md) · [Source-derived role re-election](roles/README.md)

For the single linked-name substitution, changing the source RUNPATH index to zero releases its old spelling. At NEEDED index 200 the requested longer text then fits by changing two zero bytes. Initially the writer also retained this requested NEEDED's own old terminator, and the command refused. The corrected rule omits that physical occurrence from the retained list. An independent RUNPATH that still points at 200 keeps its own permission, and the same edit refuses. Two NEEDED entries at 200 can request the same longer text. The same two bytes satisfy both, although this candidate's one-changed-operand profile declines the file. [Three original GNU programs and requested effects](source-proof/requested-window-v2.jsonl) · [Previous single-occurrence rule](trials/retained-request/product.patch)

The executable source is commit `2a29ff5c15952aec301dc26a8d2e6228e76c1d61`. With the base editor checked out using the parent page's instructions, fetch the 3,995-byte delta and build from that commit.

```sh
git fetch /absolute/path/to/spelling/candidate.bundle refs/heads/lean-package-editor
git switch --detach 2a29ff5c15952aec301dc26a8d2e6228e76c1d61
cd lean
lake build patchelf
```

The installed executable reaches 35,037 physical Lean source lines across 148 modules. The executable with the three public file proofs reaches 40,549 lines across 237 modules. Counting the two former public proofs on the same revised executable gives 38,578 lines. Their former union was 38,269 lines, so the like-for-like change costs 309 lines. The added public contract brings the full increase to 2,280. The change establishes additional behavior. Whole-program concision remains open. [Exact source and facet manifest](publication/bindings.json.gz) · [Measured runtime costs and retained choices](product-cost.json)

The native shell passed 65 upstream and 90 repository tests, with nine and one skips respectively. All 25 executed seeded checks passed, and six skipped. All 84 installed Nix and Conda ADD/SET outcomes and two calls from relocated libraries matched the earlier editor. The native registered executable and VM agreed on all 18 string placements. [Portable delta Git bundle](candidate.bundle) · [Source, native and imported graph identities](verification.json) · [Exact suite](suite.json.gz) · [Installed packages](installed.json.gz) · [Native registered replay](registered-native.py)
