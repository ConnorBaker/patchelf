# Predicting the ordinary RUNPATH and versioned replacement

The existing Lean constructors predicted the exact intermediate and published files for a GNU-linked package and two LLD-linked packages. The prediction took the original bytes, the requested dependency and RUNPATH, and the original call slots. It ran before the byte comparison and had no input for an observed edited file. The selected native for every comparison was `d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff` from product `4533b4dbc`. [Executable calls](Stages.lean) · [Ordinary CLI](../../../editor/Main.lean) · [Independent process and GNU reader](agreement.md)

| Original | Source SHA-256 | Predicted SET SHA-256 | Predicted combined SHA-256 | Reads on the combined output |
| --- | --- | --- | --- | --- |
| GNU | `58e3aa9efe29185b17b5dbb02ee6af424bf8e093e00a71839192c5c894f93765` | `96e60f0d087401d81a2dc89a944d6ae35329741653d0251f22ec17022e191f7d` | `540de6f5c4d9d71160eff8643238b0bdd46928d1a2f1dbabd87f7b38500daca8` | GOT destination 131072 still calls `answer@API_1`; NEEDED and the strong version owner both become `libanswer.so`. RUNPATH becomes `$ORIGIN/lib`. The predicted file returned 53 with the new provider at symbol offset 704. |
| LLD V1 | `4ceff593028fa8107ad6fb04dbc6d1af84291d2173089f6e7845cf383cbb3166` | `49ac1989e9e2dc99f8b1d15dfd7bcdf0cebb1f7376474182c47022320695fb5e` | `663d90384fb50b30b695ea5ed4344abedf3868f99f97330bacd6dc11ba8dc651` | `api@V1`, `left@V1`, `right@V2` at 198216, 198224, 198232. The relocated process returned 35 and its retained call returned 3. |
| LLD V2 | `04192120462e3fdea2a64a2320a1717aa0061244c27fdf8ba0fc4bd316993666` | `99d4cf4c5963f29fbf73272895a5467f13d31fe0d620120268d6d5ecae47eb3c` | `4170834379c689f9aae352c98efaca388f1f62e624a1ea2c6d2ff747a77eae15` | The first of the same three slots elects `api@V2`. The relocated process returned 88 and its retained call returned 3. |

On GNU, SET predicted one 32-byte write at 1211. REPLACE predicted four bytes at 1268 and eight bytes at 65176. Both LLD packages used one 12-byte SET at 959, then ten replacement writes including a 260,936-byte append. On both, `libversions.so` became `librevision.so` and `$ORIGIN/old` became `$ORIGIN/new`. They had equal initial sequences under the 12-role name reader. The three original slot reads distinguished them before and after editing. [GNU fixture](native.py) · [LLD source, call slots and live consumer](versioned-call.py)

## What the existing theorems give

The ordinary CLI edits an existing path before replacing dependencies, even if replacement appears first in argv. `FitPath.assignment` applies `setSearchPath false` to the original. `Wheel.second` applies the actual replacement edit to the resulting bytes. Each successful constructor proves its stage equals the ordinary dynamic edit at the default page size. The first also returns the refreshed named path. The second proves role/name transformation and retained dynamic object values. Their conditions include projected geometry, elected reference cells and held windows of the candidate writes. Independent prior capacity and ownership conditions implying both constructors' success remain open. [RUNPATH construction](../../../editor/proofs/PathConstruction.lean) · [Two stage contracts and admission](../../../editor/proofs/WheelStage.lean) · [Projected geometry](../../../editor/proofs/WheelDirectory.lean)

Two obligations remain for a general file result. The unforced caller must select these stages, honor cache and path checks, recover the tag-29 named path from the final image and publish that image under the actual parsed argv and reached IO conditions. The registered wheel equation takes a literal force flag, and its final path qualifier elects tag 15. The older i386 mixed construction proves a file action on a different implementation. The selected package equation must also establish that the fresh mapped reader on the final file at each enrolled original slot agrees with substitution on the original package. Today's three comparisons check that equation by executing both readers. Their source pools, relocation selectors and GNU version fields are still premises to derive for other inputs. [Selected forced publication](../../../editor/proofs/WheelFile.lean) · [Forced path order](../../../editor/proofs/ProjectedPath.lean) · [Older i386 constructor](../../production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/action/ordinary-path-set/mixed-publication/shipping/source-total/located-provider/early-exclusion/path-operand/README.md) · [Mapped reader](ElfInput.lean)

## Replay

From the research checkout root on the AArch64 package host, use its built selected editor and proof project. These commands compile the research reader against the same local proof dependencies, generate the untouched GNU original, predict both stages, then compare the predictions with separate invocations of the ordinary editor.

```bash
set -eu
r=$PWD
p="$r/research/denotation/package-binding"
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
export PATH="$HOME/.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin:$PATH"
export LEAN_PATH="$w:$r/editor/proofs/.lake/build/lib/lean:$r/editor/.lake/build/lib/lean:$r/editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"
(cd "$r/research/dynamic-path-window/insertion/placement/comparison/runtime-newtext/primary/sources" && lean -DwarningAsError=true -o "$w/FiniteNeed.olean" FiniteNeed.lean)
(cd "$p/.." && lean -DwarningAsError=true -o "$w/PackageBinding.olean" PackageBinding.lean)
(cd "$p" && lean -DwarningAsError=true -o "$w/ElfInput.olean" ElfInput.lean)
cd "$w"
PYTHONPATH="$p" python3 -B -c 'from pathlib import Path; import native; native.GEN["build"](Path.cwd(), "version")'
printf '%s\n' version/original.so libold.so libanswer.so '$ORIGIN/lib' 131072 > stages.args
lean -DwarningAsError=true "$p/Stages.lean"
e="$r/editor/.lake/build/bin/patchelf"
"$e" --set-rpath '$ORIGIN/lib' --output set.so version/original.so
"$e" --replace-needed libold.so libanswer.so --set-rpath '$ORIGIN/lib' --output both.so version/original.so
cmp set.so stages.mid
cmp both.so stages.out
```

To include the LLD pair in this same scratch directory, use the AArch64 LLD 22.1.8. The existing fixture executes the relocated processes and keeps originals under `lld/source` when called with an explicit directory.

```bash
export PATH="/nix/store/6i3iq0f0rmqjv0pav50hb17y2k4bjbsc-lld-22.1.8/bin:$PATH"
mkdir lld
PYTHONPATH="$p" python3 -B -c 'from pathlib import Path; import sys,runpy; runpy.run_path(sys.argv[1])["check"](Path("lld").resolve())' "$p/versioned-call.py"
for v in V1 V2; do
  printf '%s\n' "lld/source/$v.so" libversions.so librevision.so '$ORIGIN/new' 198216 198224 198232 > stages.args
  lean -DwarningAsError=true "$p/Stages.lean"
  "$e" --set-rpath '$ORIGIN/new' --output set.so "lld/source/$v.so"
  cmp stages.mid set.so
  cmp stages.out "lld/moved/prefix/$v.so"
done
```
