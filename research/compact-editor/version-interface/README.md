# Version reporting through auditwheel repair

Auditwheel 6.8.2 refused the selected Lean editor before opening the wheel for repair. Changing the version line to `patchelf 0.19.3 interface target (Lean ELF editor 0.1.0)` let the unmodified package tool complete its ordinary repair. An independently installed and moved wheel imported successfully after withdrawing its original shared-library provider. Here 0.19.3 names the pinned upstream interface target and 0.1.0 names the Lean implementation's Lake package. The evidence covers the invoked edits on this GNU AArch64 wheel. [Pinned upstream version](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/version) · [Lean package version](../../../editor/lakefile.lean) · [Measured streams, hashes and load outcomes](result.json.gz)

| Actual editor | Version output | Repair exit | Import after relocation and original-provider withdrawal |
| --- | --- | ---: | --- |
| Configured upstream `2b4b49d36` | `patchelf 0.19.3` | 0 | 73 |
| Lean `dddfd3e8f` | `patchelf (Lean ELF editor) 0.1.0` | 1 | No output wheel |
| Same Lean source with one changed literal | `patchelf 0.19.3 interface target (Lean ELF editor 0.1.0)` | 0 | 73 |

Auditwheel parses a leading numeric version immediately after the program name and requires at least 0.14.5. A separate version-only shim exposing `patchelf 0.1.0 (Lean ELF editor)` still failed. The accepted row above used a cold-built native Lean command for every call. The installed patcher source matched both the 6.8.2 release and the audited main revision `7e7bcd6aa`. [Auditwheel version gate](https://github.com/pypa/auditwheel/blob/26d25b5fa7fff2fe976a7c7c00423dcdc1334349/src/auditwheel/patcher.py#L124-L146) · [Repair entry](https://github.com/pypa/auditwheel/blob/26d25b5fa7fff2fe976a7c7c00423dcdc1334349/src/auditwheel/main_repair.py)

The 0.14.5 floor followed a report that auditwheel could finish repair while leaving the old `DT_NEEDED` name and putting a temporary filename into RPATH. The downstream symptom was failure to import the installed extension. Auditwheel added tests installing and importing the repaired wheels. We exercised those observable requirements on a newly linked package. [Issue 722](https://github.com/pypa/auditwheel/issues/722) · [Minimum-version change and integration tests](https://github.com/pypa/auditwheel/commit/d6dc14c4d6d415393b1da24577af2ce3765d14f2)

The public command loaded the provider through the input wheel's original absolute RPATH. Its successful repair traced four editor invocations. After checking the version and printing the original RPATH, it set the grafted provider's SONAME with `--remove-rpath`. In one invocation on the consumer it replaced `librelocanswer.so.1` with `librelocanswer-77105530.so.1` and set forced RPATH to `$ORIGIN/../relocprobe.libs`. The independent C++ reader found that exact name in the final ordered NEEDED list and as the bundled library's SONAME. After installing all wheels with pip and moving the installs, withdrawing the original provider broke only the unrepaired wheel. Withdrawing each repaired wheel's bundled provider then broke that import and named the hashed library. All import checks used fresh Python processes without a loader override. [Source and replay](replay.py)

Both configured C++ and the two native Lean commands exit zero on `--help` with empty stdout. Help goes to stderr (1,422 bytes for C++, 737 for both Lean commands). The Nixpkgs minimal-bootstrap test executes `--version` and checks command success. Conda-build's recipe restricts the package version and its Linux fixup calls path operations directly. Neither inspected consumer parses help text. [Nix smoke test](https://github.com/NixOS/nixpkgs/blob/e902dab146e77632cd5cf450cb73de07d785511b/pkgs/os-specific/linux/minimal-bootstrap/patchelf/static.nix#L46-L52) · [Conda-build dependency](https://github.com/conda/conda-build/blob/539da408859aa0968fc3d75856782301db5b1fb7/recipe/meta.yaml#L47-L49) · [Conda-build fixup](https://github.com/conda/conda-build/blob/539da408859aa0968fc3d75856782301db5b1fb7/conda_build/post.py#L590-L671)

## Replay

Use GNU/Linux, GNU cc and binutils, Python with pip and unmodified `auditwheel==6.8.2`. Build C++ from `2b4b49d36b62690860414dd127f567be4f1f3208` using `./bootstrap.sh && ./configure && make`. Build the baseline from `dddfd3e8ff7a36963247fffe8920ee9b97792136` with `cd editor && lake build patchelf`. Apply the patch at the repository root and repeat the same build for the candidate. Run the command below with paths to the three native executables. The replay creates and removes its own fixture and uses a compiler-generated provider hash. [Candidate patch](candidate.patch)

```sh
python3 replay.py /path/to/configured-cpp /path/to/selected-lean /path/to/candidate-lean
```

The production change replaces one literal on one existing line and adds zero maintained production lines. On the same AArch64 SDK the executable grew 64 bytes, from 8,414,792 to 8,414,856. The comparison includes no downstream source edit. Full native hashes and both repair transcripts are in the receipt. [Recorded results](result.json.gz)
