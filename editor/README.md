# Small executable ELF editor

This Lean 4.29.1 editor operates on real executables and libraries. It reads the named interpreter, sets an equal-width, shorter or longer interpreter, prints and sets SONAME, reads and sets the OS ABI and executable-stack flag, lists, adds, removes and replaces dependencies, and prints, sets, appends to, shrinks and removes RPATH/RUNPATH. It handles a single path mode for replacement, stable removal across both modes, and insertion when the declared DYNAMIC table has room. The complete command inventory remains the comparison target. [Upstream operation inventory](../research/production-cli-parity/option-reachability-67896975/selected-source-contracts.md)

From this directory on Linux with a C compiler and the pinned toolchain:

```sh
lake build patchelf
.lake/build/bin/patchelf --print-needed ./libexample.so
.lake/build/bin/patchelf --replace-needed libold.so libnew-longer.so --output ./updated.so ./libexample.so
python3 -B tests/comparison.py .lake/build/bin/patchelf
```

## Interpretation and construction

A dependency substitution maps the same function over ordered NEEDED names and version-provider filenames. Other consumers retain their names, even when a symbol or version name starts inside a search path. SET changes the selected RUNPATH text. ADD appends a colon when the old text is nonempty. SHRINK computes the new text from the original ordered dependencies, directory components and a filesystem probe. The command interprets these operations in upstream order. A subsequent rename can therefore select a different provider from one used by the shrink. [Requests and realization](Editor/Dynamic.lean) · [Directory search](Editor/SearchPath.lean) · [CLI](Main.lean) · [Upstream ordering](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2990-L3028)

The name observation is an ordered list of roles and byte strings. For a successful dynamic edit, the same reader on the emitted ELF returns the request applied pointwise to the source list. Two successful edits compose by Lean's ordinary list-map law. The public name equation leaves byte offsets and placement free. A second theorem records what this realization leaves in retired string storage at the original and active pool locations. The pool theorem derives a fitting private overwrite, its index and retention of other strings from the original slot and the requested text. The ABI setter separately has a whole-header success theorem. The implication from original layout resources to **successful whole-file dynamic editing** is still open. [Interpretation and laws](Editor/Dynamic.lean) · [Constructive pool laws](Editor/StringPool.lean) · [Header](Editor/Header.lean)

GNU version records and their auxiliaries elect the provider filename and the required or defined versions. The dynamic symbol section, runtime hash buckets and REL, RELA and JMPREL operands jointly constrain which symbol names may be live. A private old path can be overwritten. If another consumer starts inside it, the bytes from the earliest shared position through its first NUL must remain readable. This implementation fills the free prefix, selects an existing index when possible, and can place a larger pool in mapped zero padding. [References](Editor/Dynamic.lean) · [Version chains](Editor/Versions.lean)

### Interpreter

Patchelf prints the named `.interp` section. Linux opens the pathname in the first `PT_INTERP` file range, checks the range's final NUL, and stops at the first NUL. glibc also reads the spelling at the segment's mapped virtual address. For an original with a common private field and readable page backing, a different NUL-free pathname of the same byte width fits. The setter replaces that field with the new pathname and its terminator. Lean proves the setter succeeds under those original conditions, every one of those readings returns the new pathname, and the header directories are preserved. For a size change the section and program fields acquire the exact new extent. A larger spelling can move into readable space in the last file-backed page of a LOAD. When another consumer reads the old bytes, a move can satisfy both demands. Every successful resize comes with fresh readback of the counted, printed, kernel-selected and mapped names. A general theorem deriving resize success from original-file conditions remains open. On a source with conflicting readings the command can decline an unchanged request or repair a changed one. [Construction and source theorem](Editor/Interpreter.lean) · [Native controls](tests/interpreter.py) · [Linux source](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c#L813-L859) · [glibc source](https://github.com/bminor/glibc/blob/glibc-2.39/elf/rtld.c#L1069-L1081)

### Stack permissions and foreign formats

The program-header and section readers use one field schema for ELF32 and ELF64 in both byte orders. Dynamic strings also use the class-specific tag and value widths. The stack query needs only program tags and one bit. A unique marker with its flag byte in bounds and outside the bytes used to select the marker suffices to prove that the actual setter succeeds and that a fresh query reports the requested permission. A duplicate exposes two meanings. Upstream prints the first marker and Linux applies the last. The compact setter changes both so the report and the actual main-thread stack permission agree. With a missing marker it can fill a sufficiently private zero PT_NULL row. A source requiring table growth still refuses. The theorem covers the unique marker, and a separate test reads the running guest's stack permissions. [Field schema](Editor/Header.lean) · [Setter and theorem](Editor/Stack.lean) · [Guest and duplicate controls](tests/stack.py) · [Pinned upstream stack commands](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2837-L2918)

All four formats pass the interpreter, ABI, SONAME, dependency and path queries on GNU-linked inputs. In the upstream foreign compound scripts, eleven inputs still stop at the little-endian ELF64 write restriction. Alpha and IA-64 stop at interpreter memory ownership. The Linux amd64 and kFreeBSD amd64 scripts finish. The scripts observe the output file. [Four-format controls](tests/foreign_formats.py) · [Per-input results and commands](tests/upstream-suite.json)

### Shared-object name

The final active SONAME supplies the requested value on an ET_DYN file. Earlier occurrences keep their names and order even if they use the same index. An absent SONAME uses the existing DYNAMIC prefix insertion. The command checks that the named `.dynamic` and `.dynstr` sections are the owners used by the executable interpretation. Linking against an edited library records its new name in the guest's NEEDED list. The native tests run that guest and then withdraw its provider. An `@file` can supply non-UTF-8 bytes. Embedded NUL operands and disagreements between named and runtime owners remain outside this implementation's domain. [Command](Main.lean) · [GNU linker and loader controls](tests/soname.py)

### Insertion, deletion and path mode

A path edit maps a pair of mode and text. A dependency replacement maps the same spelling on NEEDED and its version-provider filename. Deletion filters ordered occurrences, including a positional flag attached to a deleted entry. Insertion prefixes a list. The CLI uses a standard ordered set of byte strings for repeated `--add-needed` arguments. Existing NEEDED occurrences keep their order and multiplicity. Successful edits reread both ordered names and, for insertion/deletion, the retained numeric entries under the stated exceptions for moved string storage. [Executable equations](Editor/Dynamic.lean) · [Command order](Main.lean) · [Positional flag semantics](https://docs.oracle.com/cd/E53394_01/html/E54813/chapter6-42444.html)

Deleting a direct NEEDED leaves the GNU version requirement intact. The same emitted executable fails to load with an inert bridge, yet returns 29 when the bridge supplies another copy of the named provider transitively. A differently named provider exporting the same version can interpose on the original and still fails to satisfy the edited file's named requirement. Removing a path leaves its old spelling in the file. SET/SHRINK perform different cleanup. [Loader and raw-byte controls](tests/deletion.py) · [glibc version checks](https://github.com/bminor/glibc/blob/release/2.39/master/elf/dl-version.c)

The original entry and name readings imply byte-for-byte success when the selected deletion is absent. A second deletion returns the first output exactly under the operation's cache-marker condition. For changed files, the original slot resources imply successful fitting string construction, and an overwrite outside the ELF header and its selected tables preserves the complete program/section directory. The changed whole-file success implication still needs the DYNAMIC, symbol, hash, version, relocation and object readers. [Deletion and compaction laws](Editor/Dynamic.lean) · [Directory theorem](Editor/Header.lean)

The compact writer checks initialized bytes of declared objects overlapping DYNAMIC. A symbol observing the `DT_RELAENT` operand can see 24 change to 1 in a file upstream successfully edits. The compact editor can refuse that edit before publication. GNU gold's local hidden `_DYNAMIC` symbol bound to the whole declared table denotes the dynamic entries themselves. An identically shaped object with another name still observes bytes. [Referent tests](tests/deletion.py) · [Object and table-root tests](tests/dynamic_objects.py)

### Choosing backing for a growing string pool

An explicit `--page-size` constrains a fresh allocation. Existing backing may already realize the requested names. The allocator preserves the original viable loader page geometries and finds a sufficiently large aligned gap for the active program table. On a GNU PIE, two requested alignments yield different table/pool layouts, the intended BSS value and the expected provider through the real loader. On the x86 strip-gap probe the compact editor can leave equal LOAD biases and still execute successfully after stripping and rewriting. Upstream's shell predicate specifically requires unequal biases. [Placement](Editor/Dynamic.lean) · [Loaded program-header and provider checks](tests/page_size.py) · [Pinned upstream strip test](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/strip-gap-rewrite.sh)

An existing LOAD can admit an in-place suffix or a copied pool in disjoint zero padding. The source and destination page mappings determine whether the loader really reads the selected bytes. Two files can have identical symbol and string coordinates but differ in the last LOAD covering the page. Alternatively a new read-only LOAD can carry the grown pool. Its program header must itself be reachable from the emitted ELF header. Re-electing the active program-header table establishes where to put it. When keeping the table and pool together would require more than 4 MiB of padding, the writer also tries the readable header LOAD for the small PHT and independent read-only backing for the pool. This let a 4 KiB path grow on a PIE with 16 MiB of BSS without materializing that BSS in the file. An affine mapping retains the relation between the loaded ELF header and `e_phoff` as well as the kernel and glibc observations exercised on the test programs. Extending the old writable LOAD through EOF can instead turn a byte of the file trailer into initialized BSS. [Page overlay regression](tests/runtime_symbols.py) · [Kernel, glibc and BSS checks](tests/program_headers.py) · [Linux ELF loader](https://github.com/torvalds/linux/blob/v6.8/fs/binfmt_elf.c) · [glibc loader bootstrap](https://github.com/bminor/glibc/blob/release/2.39/master/elf/rtld.c#L1198-L1210)

## Coverage and counterexamples

* Two GNU executables initially return 17 from a versioned provider. Both editors set the literal RUNPATH `$ORIGIN/../lib` and replace the dependency. After deleting both donors and moving each package, all four packages return 29. Withdrawing the replacement makes the kernel-launched program fail with its name in the diagnostic. The default PIE has an empty GNU hash bucket and nevertheless imports symbols through relocations. [Relocation test](tests/relocated_package.py)
* A GNU library puts its required version `CHECK_1` at the end of the old RUNPATH. Pinned upstream taints that name while shrinking, reports a successful edit and produces a library that fails to load. The compact editor retains the version and loads provider 29. Moving only an exported symbol name into the suffix gives a control on which both editors succeed. [Competing consumers](tests/comparison.py) · [Upstream cleanup](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1901-L1934)
* Shortening the declared symbol table can hide a live import or export on a file the loader can still use. Even matching symbol and hash counts can omit a JMPREL demand. Six ordinary edits preserved the loader result, and nine conflicting edits preserved the refused destination. [Symbol and relocation tests](tests/runtime_symbols.py)
* Dynamic writes currently admit canonical little-endian ELF64 x86-64 or AArch64 inputs with agreeing section and runtime owners, and registered GNU or SysV observations. Native runs here were on AArch64 Linux. Creating an absent path or adding NEEDED consumes declared spare DYNAMIC records. A full table can still require a reallocation the compact writer does not implement. Cache invalidation, split pools, general section allocation, other command families, full loader and ABI validity, and raw literal argv handling remain open. NUL-free bytes supplied to SET through an `@file` may include non-UTF-8. Page-backed placement and affine file-growth resources restrict the available layouts. [Command implementation](Main.lean) · [Full behavior inventory](../research/production-cli-parity/option-reachability-67896975/selected-source-contracts.md)

The comparison uses Lean core and Std. It imports no project code from the older implementation and has no Mathlib dependency. The live plan counts the complete maintained command and proof sources, the native output bridge, build configuration and tests separately. Whole-editor size at matched upstream coverage remains unmeasured. [Measurements and next decision](../research/current-plan.json) · [Lean and Mathlib review](../research/prior-art-and-library-reuse.md)

The command and its proofs at `e2dcba356` total 2,040 physical Lean lines, up from 1,871. It passes 36 of 75 upstream Automake entries, with 29 failures and 10 skips. One passing entry is listed twice. Four entries gained a pass, comprising the two stack tests and two foreign compound scripts. C++ passes 65 and skips 10 on the same host. Both pass all 25 runnable property cases at seed 2085591. On the older `95ebe14bf` revision a separate sufficient condition for strict in-place interpreter shortening costs 381 additional Lean lines. It admits ten of twelve original/request combinations. The ordinary setter can succeed elsewhere on one of the other two. That proof is preserved for comparison. [Upstream comparison](tests/upstream-suite.json) · [Costs and scope](../research/compact-editor/strict-shorter/README.md) · [Live plan](../research/current-plan.json)

## Replaying the Nix store-reference check

The fixture puts two synthetic, syntactically valid store paths after the real provider directory in RUNPATH. In one original, SONAME names the final store-path suffix. In the other it names an unrelated library. Both editors drop both references in the second case. With the live SONAME suffix, upstream retains both hashes. The compact editor retains only the suffix’s hash. Both outputs preserve SONAME and load the original provider. The default test searches the entire published file for each eligible 32-byte hash. [Fixture and assertions](tests/comparison.py)

The optional scanner runs the installed Nix library on a NAR serialization of each original and published file, with the two synthetic store paths as its eligibility set. It neither opens a store nor registers any path. The check was exercised with `libnixstore` from Nix `2.36.0pre20261121_24282d2`. [NAR traversal](https://github.com/ConnorBaker/nix/blob/24282d2bea08a0e19935f52e25795fa87ad263fa/src/libstore/path-references.cc) · [Hash detection](https://github.com/ConnorBaker/nix/blob/24282d2bea08a0e19935f52e25795fa87ad263fa/src/libstore/references.cc)

With the matching `nix-store` development package on `PKG_CONFIG_PATH`, run this from `editor/`. The comparison builds both GNU originals and removes its temporary files. The default command above needs no Nix development package.

```sh
(
  set -eu
  temp=$(mktemp -d)
  trap 'rm -rf "$temp"' EXIT
  cat > "$temp/scan.cc" <<'CPP'
#include <nix/store/path-references.hh>
#include <iostream>
int main(int argc, char **argv) {
    if (argc < 3) return 2;
    nix::NullSink sink;
    nix::StorePathSet eligible;
    for (int i = 2; i < argc; ++i) eligible.emplace(argv[i]);
    for (const auto &p : nix::scanForReferences(sink, argv[1], eligible))
        std::cout << p.hashPart() << '\n';
}
CPP
  c++ -std=c++23 "$temp/scan.cc" $(pkg-config --cflags --libs nix-store) -o "$temp/scan"
  python3 -B tests/comparison.py .lake/build/bin/patchelf --nix-scanner "$temp/scan"
)
```
