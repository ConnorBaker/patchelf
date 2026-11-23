# Small executable ELF editor

This Lean 4.29.1 editor operates on real executables and libraries. It reads and sets the OS ABI, lists and replaces dependencies (including the GNU version-provider filename), and reads, sets, appends to and shrinks an existing RUNPATH. The complete command inventory remains the comparison target. [Upstream operation inventory](../research/production-cli-parity/option-reachability-67896975/selected-source-contracts.md)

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

## Coverage and counterexamples

* Two GNU executables initially return 17 from a versioned provider. Both editors set the literal RUNPATH `$ORIGIN/../lib` and replace the dependency. After deleting both donors and moving each package, all four packages return 29. Withdrawing the replacement makes the kernel-launched program fail with its name in the diagnostic. The default PIE has an empty GNU hash bucket and nevertheless imports symbols through relocations. [Relocation test](tests/relocated_package.py)
* A GNU library puts its required version `CHECK_1` at the end of the old RUNPATH. Pinned upstream taints that name while shrinking, reports a successful edit and produces a library that fails to load. The compact editor retains the version and loads provider 29. Moving only an exported symbol name into the suffix gives a control on which both editors succeed. [Competing consumers](tests/comparison.py) · [Upstream cleanup](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1901-L1934)
* Shortening the declared symbol table can hide a live import or export on a file the loader can still use. Even matching symbol and hash counts can omit a JMPREL demand. Six ordinary edits preserved the loader result, and nine conflicting edits preserved the refused destination. [Symbol and relocation tests](tests/runtime_symbols.py)
* Dynamic writes currently admit canonical little-endian ELF64 x86-64 or AArch64 inputs with agreeing section and runtime owners, and registered GNU or SysV observations. Native runs here were on AArch64 Linux. SET and ADD need an existing single RUNPATH. Cache invalidation, split pools, general section allocation, other command families, full loader and ABI validity, and raw literal argv handling remain open. NUL-free bytes supplied to SET through an `@file` may include non-UTF-8. A mapped-padding growth policy uses 4 KiB pages. [Command implementation](Main.lean) · [Full behavior inventory](../research/production-cli-parity/option-reachability-67896975/selected-source-contracts.md)

The comparison uses Lean core and Std. It imports no project code from the older implementation and has no Mathlib dependency. The live plan counts the complete maintained command and proof sources, the native output bridge, build configuration and tests separately. Whole-editor size at matched upstream coverage remains unmeasured. [Measurements and next decision](../research/current-plan.json) · [Lean and Mathlib review](../research/prior-art-and-library-reuse.md)

On the full pinned upstream Automake suite the compact executable passed **5**, failed **61** and skipped **9**. Upstream C++ passed **65**, failed **0** and skipped **10**. Automake reports one script twice. Two compact passes exercised edits. On the same seed, C++ passed 25 runnable generated cases and compact passed six. Missing NEEDED and path insertion/removal operations accounted for 17 of the 19 first property failures. The maintained compact implementation at this coverage has **850 physical Lean lines**, up from 505, plus 33 C lines, 16 Lake lines and 548 lines of Python comparison tests. [All outcomes and replay commands](tests/upstream-suite.json) · [Inventory](../research/current-plan.json)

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
