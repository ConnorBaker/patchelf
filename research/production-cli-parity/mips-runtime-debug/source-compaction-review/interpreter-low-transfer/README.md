# MIPS removal on the low-interpreter successor

The source-qualified mapped-only removal theorem and the reached ordinary command compile on production `9796eb3d`. The interpreter and GNU-stack changes affect the publication side of the proof. The five modules recompiled from source were MipsPublication, MipsNormal, MipsGates, Join and Certify. The other 13 modules had identical transitive source and compiler inputs on both releases. The comparison checked 213 paths recorded by the compiler in that reused production ancestry and verified every reused research artifact against its predecessor hash. [Dependency and artifact receipt](receipt.json) · [Source applicability and actual command](../../qualified-mapped-removal/joined-5df/README.md)

The joint environment contains all 18 modules. The declaration audit checked all 709 owned declarations for standard axioms and Lean's kernel checker replayed Join and Certify. The product check matched 102 Git sources and 5,364 inherited setup-selected project artifact paths. Native and guest tests are separate from this proof transfer. [Predecessor verification](../interpreter-transfer/README.md)

To repeat the transfer, supply the SDK root, both built product worktrees' `lean` directories, the previous review's successful output directory, the exact successor executable and an absent output directory. The runner checks the prior sources and artifacts before reusing them and compiles only modules whose dependency closure changed.

```sh
python3 replay.py NEW_DIR SDK OLD463_PRODUCT_LEAN NEW9796_PRODUCT_LEAN SEALED463_REVIEW NEW9796_BINARY
```
