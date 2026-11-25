# Compiling package observations without the editor

An isolated source split lets the package interpreter compile without importing the DYNAMIC editor. At the same eleven measured package cases it removes 2,039 lines from the interpreter’s project-owned source dependencies. The whole ordinary editor grows by fourteen lines. The selected CLI remains at `4533b4db`, and the [published byte-reader comparison](../agreement.json) uses its original sources.

| Project-owned physical source lines | Published | Isolated split |
| --- | ---: | ---: |
| Editor modules imported by the byte reader | 3,062 | 1,022 |
| PackageBinding and FiniteNeed | 397 | 397 |
| ElfInput | 92 | 93 |
| Total compiled by the byte reader | 3,551 | 1,512 |
| DYNAMIC editing module plus extracted source in the ordinary CLI | 2,008 | 2,022 |

Both counts traverse the modules actually compiled by the package replay and authenticate every counted source against its receipt. Neither counts Lean, Batteries or test drivers. The published reader also imports the 166-line Batteries.Tactic.OpenPrivate. The split reader uses public declarations and has no Batteries imports. The two editor closures share Header (395), StringPool (180), Section (85), AreaQuery (43), Versions (61), SearchPath (93) and SymbolHash (127). The published reader also needs Dynamic (2,008) and ResolutionView (70). The split needs DynamicRead (38). [Patch against the frozen sources](candidate.patch) · [Counting and build procedure](replay.py)

The split moves the singleton election, nominal file-backed LOAD election, and DYNAMIC row scan into a module that imports Header. Old private aliases remain for existing proof clients. The independent comparison reconstructs the old declarations from their frozen source. Lean checks equality on all inputs for singleton selection, mapped ranges, individual cells, scans with either termination policy, and the top-level DYNAMIC reader. This includes error results. The new ordinary CLI and dynamic-prefix proof both compiled. All eleven generated file digests and eleven native case records matched the original publication, including the binding, failure phase and retained calls recorded there. The candidate executable measured SHA256 `6f14b194a805c79d6031bbf2ec53d064c796323e6541a00f49cc3fe99869bbc9`. [Primitive laws](laws.lean.inc) · [Reference cases](../agreement.md)

The frozen release proof audit rejected the candidate. All 37 registered roots passed their axiom checks. Only the serialized type of `Editor.Dynamic.neededLines_source` changed. Two occurrences of the private abbreviation for `Except String` acquire the module of the moved declarations. Substituting the old module name into the 559,863 candidate type bytes recovers the selected SHA256 `9822491d44a21b3960eec22e3b8c0a711a79afd454642c2d221b966d5b5b3aaf`. The untouched cutoff produces `dd023dc7369c7292875519126d2d28b82f884abb0114fa4b26678dfdda284cd1`. The release pin and its type comparison retain this distinction. [Frozen audit source](../../../../editor/proofs/Audit.lean) · [Optional type check](replay.py)

On GNU/Linux AArch64, run `python3 -B research/denotation/package-binding/reader-split/replay.py` with the published Lean 4.36.0-rc2 SDK selected through `LEAN_SDK_BIN`. Add `--audit` to reproduce the negative release check using the existing, pinned Batteries proof installation. The replay applies the patch in a temporary archive, builds the ordinary executable and compiles the researcher’s reader separately from its actual imports. It requires the same native build and observation tools as the published package comparison. All Git objects, binaries and test ELFs created by the replay are temporary.
