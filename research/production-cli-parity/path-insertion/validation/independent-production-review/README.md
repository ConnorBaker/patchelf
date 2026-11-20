# Independent original-production insertion review

The pinned original production writer and the complete public useful-source theorem passed independent verification. See `review.json`, `research/binding-audit.json` and the compressed original compilation records. No production or owner research artifacts were reused in this verification.

The production parent was built from bare 3b5f6f9 source and pinned Cli source on Lean 4.29.1. Its 84 compiler records passed source and actual-import hash checks. The research build freshly compiled 57 selected sources plus three audit commands; 1,868 owned declarations use only the three standard axioms. The public theorem's own research cone is 54 modules. RetainedAtResult, CertifiedWitness and OwnersMain have separate costs in `review.json`; audit sources and rejected evidence are not retired production.

The actual source-only Admission is inhabited by pristine `true` and `apt` for `$ORIGIN/lib`. Certified bytes equal the normal CLI outputs. Marking the otherwise free gap refuses this supported family without overwriting the preexisting destination, while the broader CLI succeeds using growth. Four independent normal CLI controls include both outputs and both missing-directory refusals. Eight separate owner-scanner controls demonstrate that FreeOwners is a conservative profile: symbol references to the moved pool are refused although the actual scanner can repair them.

The proved result covers both actual section/runtime DYNAMIC string views, typed validation, elected foreign segments, and per-execution literal publication-action equality. It does not establish full GNU/version/loader equivalence, successful filesystem IO, atomic publication, or every production placement. The reviewer did not execute edited ELF outputs. Inherited production sources have local heartbeat overrides; new research sources have none. See the explicit setup-recovery and failed mixed-main audit notices in `review.json`.

## Reproduce the research build

`selected-source-bundle.tar.gz` contains the selected original files and the checked-in portable verifier. Its Ordered file intentionally retains the original import; `verify.py` applies the recorded, hash-checked OriginalFields import projection. The recorded independent build used `research/build-research.py`; that script is an exact historical driver with original stage paths. The following portable recipe uses the bundled verifier instead. The recipe itself is not a claim that an arbitrary cached project is consistent.

Use the pinned SDK from `production/source-manifest.json` and a freshly built production 3b5f6f9 project with pinned Cli7802da01. A fresh parent can be prepared from local repositories containing those commits:

```sh
mkdir -p "$REPLAY/parent"
git -C "$PRODUCTION_REPO" archive 3b5f6f9a8e90e8e9bf6d3dba2d345f8d0210ab2f lean version | tar -x -C "$REPLAY/parent"
mkdir -p "$REPLAY/parent/lean/.lake/packages"
git clone --no-hardlinks "$CLI_REPO" "$REPLAY/parent/lean/.lake/packages/Cli"
git -C "$REPLAY/parent/lean/.lake/packages/Cli" checkout --detach 7802da01beb530bf051ab657443f9cd9bc3e1a29
(cd "$REPLAY/parent/lean" && PATH="$SDK/bin:$PATH" LEAN_SYSROOT="$SDK" LAKE_OVERRIDE_LEAN=true LAKE_NO_CACHE=true LAKE_ARTIFACT_CACHE=false "$SDK/bin/lake" --no-cache build)
mkdir "$REPLAY/research"
tar -xzf selected-source-bundle.tar.gz -C "$REPLAY/research"
python3 "$REPLAY/research/research/production-cli-parity/path-insertion/validation/typed/verify.py" "$SDK" "$REPLAY/parent/lean" NativePublic CertifiedWitness --output "$REPLAY/proofs"
```

Do not substitute artifacts from a changed-source world. The original raw records include actual import hashes and captured pre-compilation artifact hashes; `parent-audit.json` and `binding-audit.json` report their checks. `source-manifest.json` supplies all parent source hashes and SDK binary hashes.

For the exact three-case end-to-end replay, expose `REPLAY/proofs`, the parent's `.lake/build/lib/lean`, and its pinned Cli `.lake/build/lib/lean` through `LEAN_PATH`, then run bundled `source-stage/replay-certified.py --lean "$SDK/bin/lean" --patchelf "$REPLAY/parent/lean/.lake/build/bin/patchelf"`. Its expected inputs are the exact installed hashes in `certified-controls.json`; use `--system DIR` for another directory containing those files. Unique temporary input/output files are used and the occupied-gap destination sentinel is checked.
