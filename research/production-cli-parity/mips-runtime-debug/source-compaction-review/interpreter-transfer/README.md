# MIPS removal proof on the interpreter and PHT successor

On production `4632802d`, the unchanged MIPS source certificate still implies the reached ordinary `--remove-needed libfoo.so --output OUT INPUT` command performs its specified write. This review rebuilt the research modules needed to transport that proof. [Statement and source domain](../../qualified-mapped-removal/joined-5df/README.md) · [Build and kernel receipt](receipt.json)

All 18 research modules transitively import the production module `ClassView`. This revision changes its executable interpreter setter. Comparing the old and new compiler setup records therefore places every module in the set requiring source-based recompilation. Eight production modules have changed source or artifact hashes in total. Every freshly compiled research artifact reproduces the predecessor's artifact hash, including the two top modules. [Per-module dependency witnesses](receipt.json) · [Dependency comparison](reverse.py)

The check compared the 102 original project sources with Git and 5,364 inherited project artifact paths with the selected production build. It recompiled all 18 research modules against that build in a clean research import directory. All 73 transitive research bindings remained consistent. Independent kernel replay covered Certify and Join. The declaration audit traversed all 709 owned declarations for standard axioms. No production compilation or guest execution was required for this proof transfer. [Predecessor controls](../joined/README.md)

To reproduce, provide paths to both pinned built production worktrees (their `lean` directories), the SDK root and the immutable successor binary. The runner obtains the unchanged research sources from the tracked joined source manifest. The new output directory must be absent.

```sh
python3 replay.py NEW_DIR SDK OLD41E_PRODUCT_LEAN NEW463_PRODUCT_LEAN NEW463_BINARY
```
