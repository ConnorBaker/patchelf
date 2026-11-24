# When the same provider pathname changes during SHRINK

The ordinary search can see two different files at one pathname. On Debian arm64 we added a second existing libbz2 NEEDED to the installed bzip2 and set a three-directory RUNPATH. During the first open of a wrong-machine header, we atomically replaced its pathname with a link to the installed libbz2. The first descriptor continued to read its original regular file. The second open saw the new library. Linux inotify reported the first open, and strace delayed open returns to schedule the rename. All syscall results came from the real filesystem. [Exact native, library, inputs and observations](results.json) · [Reproduce the two editors and the bzip2 round trip](vary.py)

| Eligible answers for the repeated name in the first directory | Retained directories |
|---|---|
| Always false | later |
| Always true | first |
| False, then true | first and later |

Both the pinned C++ editor at `2b4b49d36` and the Lean candidate at `8dd16ada` visited the same nine candidates and produced the third outcome. In the first directory the answers for libbz2, libbz2, libc and the loader were false, true, false, false. Three candidates remained in the second directory and two in the last. C++ made nine status checks followed by three opens. Lean made nine open attempts, six of which returned ENOENT. Both edited programs compressed and recovered 2,800 bytes. The advancing source constructor predicted the entire Lean output and all nine answers. It uses the actual monad-polymorphic directory loop with Lean core's lawful lift into StateM. The proof uses its pure and bind equations. A successful file-effect claim requires those classifications at their successive IO worlds. A fatal provider read is outside this claim. [Lean 4.36.0-rc2 lift laws](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Init/Control/Lawful/MonadLift/Basic.lean#L42-L52) · [Source constructor and complete IO law](../../multiple/advancing.patch) · [Executable file and stationary comparison](../../multiple/Varying.lean) · [Filesystem bridge](../OpenFacts.lean)

## Source domain and cost

We compared the same 17 original files with the final ordinary native and the certified constructor. They included nine installed Nix paths already at a fixed point, deliberately lengthened working copies of patchelf and libbz2, and all four earlier singleton positives. Every file matched byte for byte. For changed inputs we separately executed the original and emitted role readers, the raw path-window comparisons at both storage origins, and the initialized DYNAMIC object reader. The retained observations concern enrolled readers. The four old positives establish a measured intersection of the constructor domains. [Package inputs and fixture generator](../../inventory.py) · [Reproduction on the same packages](../../multiple/Packages.lean) · [Comparison of individual observations](Domain.lean)

| Additional working DSO inputs | Old singleton | New constructor | Ordinary SHRINK |
|---|---|---|---|
| One dependency, ordinary paths | change | change | 2 candidate classifications |
| Duplicate absolute missing directory | change | change | 3 classifications |
| Two identical NEEDED entries | declines | change | 4 classifications |
| Invalid UTF-8 only in a retired component | change | change | 2 classifications |
| Invalid UTF-8 remains in a relative component | declines | change or keep | 2 or 1 classifications |
| Separate named string or DYNAMIC section, same or different contents | declines | declines | refuses all 4, preserving input |

All ten DSO originals and outputs called their provider and returned 31. The split-owner disagreement with upstream is independent of the recording proof. Lean prints each separately named path and then refuses SHRINK at the original owner check. C++ accepts all four, including both cases where the extra section has identical contents. In the two same-content cases its path becomes the provider directory. With a differing named pool C++ keeps the original bytes. With a changed named DYNAMIC role it retains the printed spelling while changing file bytes. [Paired independent owner controls](controls.py) · [Lean result and legacy-domain check](Domain.lean)

For the source at `1707d35e2`, the factored stationary proof distribution has 7,605 proof-inclusive Lean lines. The advancing distribution has 7,638 comprising 4,008 ordinary, 668 extra product and 2,962 proof-client lines. Both use the identical native. The 33-line increase comprises 25 in Recorded, 4 in the file constructor and 4 in a separately shared geometry transport. The latter repairs the matching path-construction proof. The single general file law handles advancing and stationary answers. Both distributions additionally count 101 C++, 18 Lake, 119 proof build and audit, 6 toolchain/manifest, 94 verifier and 26 receipt lines. The advancing total is 8,002. The historical 5b experiment measured +32 for the same state generalization with its earlier file interface. [Stationary receipt](../../multiple/factored.json) · [Advancing receipt](../../multiple/advancing.json) · [Original singleton comparison](../README.md)

## Replay

Use Debian arm64 with GNU cc, the installed bzip2, strace supporting delay injection, and Python 3. After applying the referenced advancing patch to its recorded base and building the ordinary command and proof package, set `R` to that checkout, `Q` to this evidence directory, and `CPP` to the built pinned upstream executable. These checks use a new temporary directory.

```sh
D=$(mktemp -d)
trap 'rm -rf -- "$D"' EXIT
editor="$R/editor/.lake/build/bin/patchelf"
python3 -B "$Q/controls.py" "$D" "$R" "$editor" "$CPP"
python3 -B "$Q/vary.py" "$D" "$CPP"
python3 -B "$Q/vary.py" "$D" "$editor"
cd "$R/editor"
DOMAIN_CASES="$D/extra.tsv" lake -d proofs env lean --load-dynlib="$R/editor/.lake/build/lib/libelf__editor_Editor.so" "$Q/Domain.lean"
VARYING_ROOT="$D/changing" lake -d proofs env lean --load-dynlib="$R/editor/.lake/build/lib/libelf__editor_Editor.so" "$Q/../../multiple/Varying.lean"
```

With the installed-package inventory available, also export `NIX_FIXUP_CASES` to its two-column tab-separated file of source and expected output paths. Domain uses that list to check all its changed role, window and object readings. The package replay checks all 17 original decisions and emitted files.


The selected release `c653274db` repeated this experiment on Ubuntu 24.04 AArch64 using its own `5d9fc6f4` native and shared library. Its nine opens produced false then true at the repeated pathname. The stateful constructor predicted the published file byte for byte and bzip2 recovered all 2,800 bytes. The selected 17-case hook replay also matched every returned assignment against the file the ordinary command actually produced. Nine unmodified Nix files issued no writes. Changed patchelf and zlib copies each used one assignment and retained their version outputs. In read-only copies those attempted writes failed and the hook still returned zero. [Search experiment](vary.py) · [Public file comparison](../../multiple/Varying.lean) · [Hook and byte comparisons](../../multiple/Packages.lean) · [Selected executable and source hashes](../../../../resolution-note/repeat/direct-shared-package.json).
