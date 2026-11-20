# Ordinary CLI completeness at selected 5df

This is a source/dispatch audit, not an assertion that recognizing an option establishes parity. C++ authority is upstream `2b4b49d36b62690860414dd127f567be4f1f3208` (`src/patchelf.cc` blob `1e55df093aa8b289fe3c44417b3ac141547105be`), the previously pinned master/unstable implementation. No claim is made about a subsequently changed remote HEAD. Production authority is `5dfb78bf446ad9af39fbd4bf287079a4358551de`, executable SHA256 `994dbd18289414d727358fc4f0a424856b73848888d55f6941d02ffa358ea7c0`. The correction below is separately based on `4632802d`.

## All recognized operations and applicability

C++ has 34 recognized spellings, including aliases; all are recognized by `CLI/FlagArgs.lean:39–48,114–157`. The typed fallback and class-specific routes are different applicability domains. “Implemented” below means an actual computation exists, not full useful-source or loader equivalence.

| Spellings | Actual selected5df computation and remaining boundary |
| --- | --- |
| `--help`, `-h`, `--version` | Immediate parser return; help goes to stderr, version to stdout. Lean additionally advertises its legacy subcommands. |
| `--print-os-abi`, `--set-os-abi` | Typed and class-aware header-byte operations. Class route checks record overlap before changing EI_OSABI. |
| `--print-interpreter`, `--set-interpreter`, `--interpreter` | Raw/count-preserving operand acquisition, class-aware and typed PT_INTERP/section handling; empty setter is a command no-op. Allocation/mapping profiles remain explicit. |
| `--print-soname`, `--set-soname` | ET_DYN-only, last SONAME, missing/empty print is silent. Raw byte request; ordinary foreign stored/allocation and two-role observations now exist. Split-role new-long and i386 allocating profiles remain bounded/refusable. |
| `--print-rpath`, `--set-rpath`, `--add-rpath`, `--remove-rpath`, `--force-rpath` | Actual class-aware ordinary/foreign branches plus typed fallback. Last RUNPATH takes precedence over last RPATH. Set/add/force distinction, absent-empty no-op and standalone row removal are distinct meanings. Supported flag subsets, cache absence, relocation and i386 role gates differ. |
| `--shrink-rpath`, `--allowed-rpath-prefixes` | Filesystem probe world: retains relative components, prefix filtering and unresolved NEEDED probes; constructs replacement text. It is neither removal nor section deletion. Foreign route exists but is not closed under arbitrary print/loader flags. Prefix operands still use a Lean String, unlike raw path operands. |
| `--print-needed`, `--add-needed`, `--remove-needed`, `--replace-needed` | Ordered names, full counted raw add/remove operands; first-NUL visible addition, simultaneous replacement and GNU version-file updates. Stored reuse and allocation are separate routes. Nonempty add/remove source laws are bounded; arbitrary maps, aliases, fresh allocations and all flags are not collectively certified. |
| `--print-execstack`, `--clear-execstack`, `--set-execstack` | Class-aware stack reader/setter, including placement support. Print suppresses both writes; clear wins over set. Combined foreign path/NEEDED requests can miss this route. |
| `--no-default-lib` | Typed implementation plus class-aware same-table selected first DT_FLAGS_1 or spare insertion. Alone works on the ordinary foreign package below. Combined foreign path operation was unhandled despite both individual operations succeeding. |
| `--add-debug-tag` | Typed first-present identity or DT_DEBUG insertion. No foreign class route: ordinary ARM32 zlib refuses even though C succeeds. |
| `--clear-symbol-version` | Typed symbol/version-index update; no foreign route. Even an absent requested symbol on ordinary ARM32 zlib reaches `not64Bit`; C succeeds. Operand acquisition remains UTF8/String rather than raw counted bytes. |
| `--rename-dynamic-symbols` | Typed map/hash/version-aware operation. No general foreign route; map text remains UTF8/String. Duplicate-source checks and blank-line stop exist. Not implied by SONAME/NEEDED coverage. |
| `--build-resolution-cache` | Real typed NixOS note producer with original note rejection, warnings and stage invalidation. No general foreign producer. Loader evidence applies to the explicitly patched proposed loader, not stock glibc. |
| `--page-size` | Positive initial decimal run as C `atoi` uses; passed to actual placement. It does not establish arbitrary input geometry or guest kernel page size. |
| `--no-sort`, `--no-clobber-old-sections` | Options propagate to applicable writer branches, with no independent universal preservation theorem. Exact C sorting/layout is not denotation; explicit old-byte retention is a requested writer policy. |
| `--output` | One-input restriction, `@file` acquisition and output publication. Some filename operands remain Lean String paths, so recent raw operation operands do not establish all raw filesystem-name support. |
| `--debug` | Enables logging; `PATCHELF_DEBUG` also enables it. Exact debug text is not equated across implementations. |

Code authority: [flag parser](../../../lean/Patchelf/CLI/FlagArgs.lean), [public dispatch and stage order](../../../lean/Patchelf/CLI/Flags.lean), [class loader flag operation](../../../lean/Patchelf/Elf/ClassDynamicFlags.lean). Typed fallback is ELF64 little-endian; a missed foreign specialized route falls into that parser. Source references and historical counts in earlier `foreign-architectures.md` and `after-runpath-frontier/README.md` describe their named cuts; they do not establish current closure under flag combinations. In particular the old GNU-definition cleanup counterexample has its separate later fix and is not repeated as an unfixed5df defect here.

## Ordering and interaction inventory

Upstream [patchElf2:2981–3047](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2981) fixes operation order independently of argv order: print interpreter; print/set ABI; print/set SONAME; set interpreter; print path; stack print/clear/set; shrink/remove/set/add path; print NEEDED; remove/replace/add NEEDED; clear versions; NODEFLIB; DEBUG; cache; rename. Selected typed `flagRunActions:102–220` follows it; specialized foreign branches implement only subsets and are the main interaction frontier.

Parser singular values use the last operand; repeat add/remove requests form full-counted ordered sets and repeat replacement source keys use the last destination. `--shrink-rpath` wins over remove/set/add; remove wins over set/add. `--print-execstack` wins over clearing/setting, and clear wins over set. `--set-rpath` plus `--add-rpath`, cache plus force-rpath, and nonempty output plus multiple inputs are rejected before files. Options accumulate across filenames; a later file error does not undo an earlier publication. Unknown option-looking text is treated as a filename in both parsers. Rename occurs after cache production, so their combined layout and retained-observer checks must be tested, not inferred from each operation alone.

## Minimal ordinary discriminator and bounded correction

On the unmodified Debian ARMhf `zlib1g` library (SHA256 `3be252240c726af7af9a54e385e660c6302e0d31610231340fa0da118efa252b`), selected5df accepts `--no-default-lib` alone and a normal RUNPATH setter alone. The compound request

```sh
patchelf --no-default-lib --set-rpath /opt/package/lib --output out.so libz.so.1.3.1
```

fails with `ParseError.not64Bit`, preserving an existing output sentinel. Both argv orders fail identically. C++ succeeds. The root cause is the disjoint `flagFile` eligibility guards (`5df Flags.lean:514–521,576–586`), not unsupported NODEFLIB or unsupported path construction.

Correction `2a27fcea` on exact463 uses the original path operation, original replacement operation and original `setNoDefaultLib`, in upstream stage order, before the existing single guarded publication. It permits NODEFLIB only on the foreign path branch; native eligibility and all cache, relocation, role and publication checks remain. The same table must be elected through the section and runtime reader for the actual flag edit. No arbitrary section rebinding or separate writer is added.

Independent readings in `check.py` nominate both SHT_DYNAMIC with its linked pool and PT_DYNAMIC with its bounded mapped DT_STRTAB. For each root the requested path is RUNPATH `/opt/package/lib`, first DT_FLAGS_1 is original bits OR `0x800`, and original NEEDED/SONAME strings and other numeric rows are retained. GNU_HASH's mapped payload is observed rather than freezing its relocatable address: C moves that table on ARM while preserving its bytes. The first comparator froze its address and correctly failed; its failed directory remains retained. This is a bounded real-package observer set, not every ELF referent.

The same checks expose an upstream endian defect. On s390x C++ inserts FLAGS_1 `0x8000000000000` instead of `0x800`: [patchelf.cc:2243](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2243) assigns the value without `wri`. Candidate emits the requested numeric bit in both roots. This divergence is recorded, not emulated as desired meaning. ARM agrees with C. `guest.py` independently proves its runtime consequence: path-only permits default-directory libc; correct NODEFLIB prevents that resolution; explicitly supplying libc restores actual zlibVersion()==`1.3.1`. The wrong C bit still permits default libc. These are finite same-loader observations, not full ABI correctness.

Replay with explicit real-package/tool paths and new output directories:

```sh
python3 check.py --arm ARM_LIBZ --s390x S390_LIBZ --candidate CANDIDATE --prior SELECTED_5DF --upstream PINNED_CPP --work NEW_DIRECTORY
python3 guest.py --library S390_LIBZ --candidate CANDIDATE --upstream PINNED_CPP --assembler AS --linker LD --qemu QEMU --loader GLIBC_LOADER --glibc GLIBC_LIBDIR --tool-libs BINUTILS_HOST_LIBDIR --assembly ../foreign-soname/ordinary/s390x-client.S --work ANOTHER_NEW_DIRECTORY
```

The failed initial source build placed two adjacent documentation comments and did not compile; the corrected source compiled Flags/Main and their native targets in the full203-job graph. A preceding cwd mistake failed before editing/copying; its unintended empty build was terminated, not counted. No new full suite or formal source-useful composition theorem is claimed by this audit.

Final local candidate is `2a27fcea`, SHA256 `05f5e65c7081dab1d6ab96c9fd63219ed6829464dd6ee16add1f6ddcca5ca4ed`. `metadata.json.gz` contains four original5df sentinel-preserving refusals and eight corrected/C publications (both argv orders, both architectures); candidate satisfies all four requested two-root effects, C agrees on ARM and has the recorded s390x bit defect. `guest.json.gz` contains twelve actual paired observations, including two candidate default-lib denials and successful explicit-provider recovery. `build-receipt.json.gz` binds all actual tracked Lean sources and both fresh reverse modules to the frozen binary; independent final integrated import-binding review remains the join owner’s responsibility.

### What the loader reads when flag rows repeat

The positive package controls establish the effective NODEFLIB bit with a single active DT_FLAGS_1 row in the edited DYNAMIC table. On a separate s390x duplicate-row intervention, 9796eb3d accepted all three files. Editing flags [0, 0] yielded [0x800, 0], and the running client still found default libc. With [0, 0x800] the original client could load libc only when its directory was supplied explicitly. Setting the first row therefore does not imply an effective NODEFLIB request over the entire admitted domain. These guest observations do not establish portable ELF validity for duplicate rows. The replay re-elects the dynamic program header from each output and runs the real loader with both search configurations. [Three original/edited pairs](root-duplicate-9796.json) · [Replay on the guest.py fixture](duplicate-flags.py).

The glibc dynamic reader explains the measured ordering. It traverses entries up to the first DT_NULL, stores the pointer for each recognized tag at its tag index on every occurrence, and reads the indexed DT_FLAGS_1 value into l_flags_1. The last recognized row supplies that value. Patchelf's upstream selection takes the first matching DT_FLAGS_1. A compound target that supports both consumers should account for both selections. [glibc dynamic indexing and flag assignment](https://github.com/bminor/glibc/blob/glibc-2.36/elf/get-dynamic-info.h#L39-L63) · [glibc loader flags](https://github.com/bminor/glibc/blob/glibc-2.36/elf/get-dynamic-info.h#L151-L155) · [upstream selection](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2214-L2230).

The candidate b73011a2 sets the first and last rows. In an independent three-row s390x input with original values [0, 64, 0], its actual pure writer emits [2048, 64, 2048]. Exactly two file bytes change. When both outer rows are already set it preserves the entire file. The guest fails default lookup and succeeds with explicit libc in both cases. A second intervention reuses one PT_NOTE header to elect a vendor payload of length one, with its virtual address mapped to its file byte. Relative to the first value word, offsets 0 and 32 contain unchanged bytes inside the outer words. The candidate refuses both. The same two-byte flag edit retains these elected bytes and gives the requested guest behavior. Offsets 6 and 38 model genuine conflicts, while offset 16 in the middle word is admitted. This distinguishes feasibility of the requested byte effects from a conservative whole-word guard. [Five source/output comparisons and guest statuses](root-three-flags-b730.json).
