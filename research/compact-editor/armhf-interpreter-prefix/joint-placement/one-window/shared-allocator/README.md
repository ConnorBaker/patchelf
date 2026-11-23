# Shared interpreter and string-pool storage

The package selects its interpreter through the named section, kernel file range, and mapped address. Dynamic readers require the old name sequence with a new RUNPATH before NEEDED. A guest can also read a header field, distinguish two mappings of a file page, or store through DT_STRTAB. Nix scans the emitted bytes for eligible store hashes. These consumers distinguish several realizations that print identical names. [Original subscriptions](../subscriptions.py) · [Normal commands and guests](replay.py) · [Nix builds and queries](references.py)

## Growing a LOAD in the ordinary setters

Each patch builds the ordinary Main and its all-input printBefore theorem from c8b905da8. The alternatives change Interpreter.resize and Dynamic.place for fresh interpreter and absent-name storage. After changing the physical backing, both reselect the site before writing fields. The growing pool on an existing dynamic name can also require updates to indices at absolute file offsets. Both augmented commands still use the former allocator on those requests. [RW changes](rw.patch) · [RX changes](prefix.patch) · [Removing the former allocator](prefix-only.patch)

| Ordinary implementation | Lean lines in Main closure | Including separate proof | Three subscribed readers, compound command | Prebuilt scripts |
|---|---:|---:|---|---:|
| Selected 19d131f2 | 2,414 | 2,578 | Refuses, destination retained | 8/16 |
| Reback writable LOAD caf8690a | 2,487 | 2,651 | 20,167 B, eight headers, guest exits 0 | 8/16 |
| Lower first readable nonwritable LOAD d03bf93c | 2,481 | 2,645 | 15,520 B, eight headers, guest exits 0 | 8/16 |
| Lower first LOAD and delete former allocator 18b39717 | 2,373 | 2,537 | Same issued bytes as preceding row | 6/16 |

Each command ran upstream tests/no-rpath-prebuild.sh for all 16 architectures. Removing the old allocator loses armel and armhf and removes fresh allocation for callers with original-coordinate writes. ET_DYN, a zero header VA or insufficient space below the first VA cannot use this prefix. Its deletion result does not match prior functionality. [Exact architecture outcomes](architectures.log) · [Full issued-file digests](registered.json)

RW copies the original backing-page prefix, the file payload and the former zero-filled memory to the end. It relocates the corresponding segments and sections, then stores the fresh interpreter or pool. RX translates original file coordinates by one common aligned delta, extends the first LOAD downwards, and leaves the original header at its original virtual address. The active file header records new directory offsets. Both keep in-place, already-stored and tail choices. RW tries the old fresh-header choice first. RX tries translation first. Two sequential singleton allocations make the three- and four-subscriber results. Those bytes match bare, printed and sequential public invocations. The final provider is found at the last RUNPATH component without LD_LIBRARY_PATH. A source-success theorem for the complete ordinary allocation is open. [Expanded replay](replay.py) · [Original zero exposure](../zero-exposure/README.md)

The original interpreter spelling occurs once in each three- and four-subscriber source. RW leaves one obsolete spelling in their standalone and compound results. RX leaves zero. With an originally read-only DT_STRTAB the guest store faults. RW changes the outcome to exit 77. With the original pool on a writable LOAD the same guest starts at exit 77. RW retains 77, while RX faults. An explicit mprotect to read-only before the store causes both to fault. Thus retaining the original effective protection of a moved role requires the elected role's original protection. [Source construction, provider and real guest](replay.py) · [Issued bytes](registered.json)

## Retiring unclaimed interpreter bytes

An ELF symbol declared as a one-byte object at the old interpreter's first slash made the selected setter retain a dead Nix store hash in a successful standalone or compound longer-path edit. Upstream dropped the reference and changed that running guest from 0 to 1. The two changes below remove the reference and retain guest exit 0. A separate symbol enrolling the original pathname through its NUL requires the Nix reference to survive. An interior hash byte, the final path component through NUL, and a shorter in-place assignment distinguish independent constraints. The guest reads every byte of the stated interval. The derivation declares the donor as an input and actual Nix queries the result's recorded references. The exact source and result hashes depend on the temporary store's evaluation path. [60 public transactions](nix-references.json) · [Guest, real Nix builders and scanner](references.py)

Both changes replace privatePrefix with a replacement of old bytes by zero, overridden by the original bytes on enrolled intervals. Interpreter retirement also keeps the new payload interval and validates the separate spelling write. Dynamic-string retirement uses the same override. The first variant copies interval intersections. The second selects each byte using Array.mapIdx and List.any. Its optional indexed-read law follows from the core Array.getElem?_mapIdx. A byte outside the replacement is absent. An enrolled but missing source byte leaves the requested value. This is an equation for supplied intervals. Whether the interpreter discovers the complete extent of a pointer that is later consumed as a C string is a separate obligation. [Interval changes](retire.patch) · [Pointwise changes and theorem](point.patch)

| Alternative | Ordinary Lean lines | Including DEBUG proof | Native SHA-256 prefix |
|---|---:|---:|---|
| Original | 2,414 | 2,578 | 19d131f2 |
| Copy intersections | 2,411 | 2,575 | a5b2f247 |
| Per-byte interpretation | 2,413 including four indexed-read proof lines | 2,577 | 964b3fd2 |

The counts include each distinct project Lean source imported by Main, once. The existing unimported DEBUG proof contributes 164 lines in the third column. All variants reuse the same standard library. On an actual 3,820-byte original interpreter with 1,024 disjoint one-byte ELF symbol subscriptions the whole command produced identical bytes in the two retirement variants. Copying intersections took a median 4.23 ms and testing every byte against the list took 70.00 ms in five runs on this host under concurrent work. [Raw timings and hashes](benchmark.json) · [Source and invocation](benchmark.py)

## Replay

Apply one patch at a time to a disposable export of c8b905da8. From editor run lake build patchelf Editor.DynamicPrefixProof. Run the following with Debian/Ubuntu i386 glibc 2.39 and QEMU user-mode. The Nix comparison requires nix-build and nix-store, and cleans its private store on return.

    python3 replay.py EDITOR QEMU_I386 I386_LD I386_LIBC
    python3 references.py QEMU_I386 I386_LD I386_LIBC RECEIPT EDITOR...
    python3 benchmark.py SELECTED INTERVAL POINT

The registered receipt compresses each success as size, program-header count, program-directory file offset, section-directory file offset, original spelling count, real guest status, and full SHA-256. A refusal records status, stdout and diagnostic. The normal expanded replay also checks stdout and the path decoded from both linked and active tables. [Pinned fixtures](../README.md) · [Guest library provenance](../../page-alias/README.md)
