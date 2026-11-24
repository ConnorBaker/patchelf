# Reusing a resident spelling for a versioned dependency

The ordinary `--replace-needed` can satisfy all name reads by changing two original indices and preserving the entire string pool. The same assignment theorem covers fitting SET after its separate path-retirement step. It records the first resident offset selected by the actual interner, including its preference for the occurrence's incumbent when that already reads the requested value. Each changed index must fit its own field. This matters for ELF64 because the NEEDED operand is eight bytes while the GNU version filename is four. [Assignment proof](Resident.lean) · [Earlier package discriminator](../README.md)

## What follows from the original

* For any original reference list and pool meeting the role, resident-spelling and width conditions, `assignResident` establishes exactly which words the ordinary assignment fold writes, in order, and that its returned pool is unchanged. It uses the original `atIndex` and `stored` and runs no editor to obtain its prediction. The fitting specialization recovers the entire previous `Fit.assignSame` declaration, including both old-section modes. This applies to independently linked files. By itself it says nothing about whether a subscriber permits a proposed write. [General law](Resident.lean) · [Fitting specialization](Winner.lean)
* `projected` derives the fresh role/name reading from the source-elected indices and old pool. Its structural premise says that the fresh numeric reader returns the projected role, physical offset, width and selected index for **each occurrence**. Consequently the proof establishes every resulting spelling without trying to validate it by calling the final name reader. It reuses the selected roster traversal. A separate use of the original object query's locality proves retention of the enrolled initialized DYNAMIC objects. The byte-observation guard covers additional subscribers, including the GNU version-filename observer below. [Roster derivation](Projected.lean) · [Object and permission derivation](Case.lean)
* `packageFile` assumes only that the source is one of two quoted GNU files and that the request is among 18 resident names. It gives the actual source-predicted two writes, exact output for every page size at the pure edit, all original roles with the pointwise replacement applied, preserved DYNAMIC objects, and the quiet bare POSIX file action. The latter accepts any plain UTF-8 input filename and the actual source-read effect. It identifies the bytes supplied to the production writer and preserves its write-error handler. The default file entry has no explicit page-size flag. [File theorem](Finite.lean) · [File and role conclusions](Case.lean) · [Ordinary argv bridge](File.lean)

Two structural facts still use the proposed output. The finite certificate reopens the image on the two-word assignment and checks that the SHT roster, elected DYNAMIC descriptor and entire selected pool have their predicted values. It then decodes the actual output operands and checks the numeric projection above; this includes changed active DYNAMIC and GNU version words. The constructor does not test the final spelling map, object values, edit success or CLI success to establish them. For an arbitrary source, successful evaluation of this certificate includes the two structural checks. Only the two by-value files have the unconditional closed discharge. A stripped independent byte representation was also accepted by the executable certificate and its process ran 17 then 43 with a retained zero. This execution adds no case to the closed theorem. A general original-only implication still needs transport of the changed numeric and geometry reads. [Remaining finite checks](Case.lean) · [Certificate on the stripped source](Probe.lean)

## Independent package observations

GNU bfd linked `prefix-libvalue.so` as both NEEDED and version provider inside the suffix of the RUNPATH. The package was moved after linking. The original indices for RUNPATH, NEEDED and vn_file are 28, 53 and 53. For the 17 nonempty proper suffixes the two replaced words select 54 through 70. For `watched`, independently resident as a symbol name, they select 1. Both routes retain RUNPATH, the symbol and auxiliary version names, and all other file bytes. The Python replay independently reconstructs every winning file with two typed scalar writes, reopens the links, invokes GNU readelf and calls the versioned function and exported one-byte object via glibc. With both print flags, the successful invocations printed the original RUNPATH and NEEDED and produced the same files. Withdrawing the shorter provider caused a load failure. [Source, independent byte prediction and execution assertions](build.py)

| Exported byte reads | Original (provider, byte) | Ordinary replacement |
| --- | --- | --- |
| Independent storage | 17, 127 | 18 changed successes, each 43, 127 |
| Second byte of the original four-byte vn_file word | 17, 0 | 18 changed successes, each 43, 0 |
| First byte of the same word | 17, 53 | 18 refusals, destination sentinel intact. Forcing the predicted bytes gives 43 and the newly selected index byte |

Here the provider's requested spelling matters; a fixed numeric index matters only where independently subscribed. The older pinned upstream can choose separate offsets for the NEEDED and version spellings while glibc resolves the same provider. [Upstream reference and matched command](../README.md) · [Upstream implementation](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2000-L2139)

## Trust, cost and replay

The reusable assignment, projected readings, file bridge and `Fit.qualify` depend on `propext`, `Classical.choice` and `Quot.sound`. The native decision for the closed fixture has extra compiler trust. The output of Lean on its defining module is:

```text
'Resident.packageFile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Resident.two._native.native_decide.ax_1_1]
```

A separate `leanchecker --fresh` accepts the combined graph including that axiom. For one positive pair the alternative `example : (Resident.certificate PackageInput.high "prefix-libvalue.so" "libvalue.so").isSome := by decide +kernel` reached the kernel memory limit with `lean -M 768 -DmaxHeartbeats=400000`, within the twelve-second time bound. This supplies no kernel-only discharge of that pair. [Finite specialization](Finite.lean) · [Release and package audit](replay.py)

| Like-for-like project Lean, including all 25 release roots | Lines |
| --- | ---: |
| Selected editor and proofs (3,864 ordinary, 668 other product modules, 1,355 clients) | 5,887 |
| Only the general assignment plus the previous complete fitting law (replace 52 lines with 93 + 35) | 5,963 |
| Both file goals, shared assignment | 6,183 |
| Both file goals, separate winner proofs | 6,186 |
| Including the 101 generated lines quoting the original source and its variants | 6,284 / 6,287 |

The +296 shared result adds 93 for the resident assignment, substitutes 35 for the original 52-line fitting proof, and adds 41 for the realization, 61 for the numeric-to-name implication, 77 for the certificate, 29 for the file bridge, 11 for the finite discharge, and one net line to the common command adapter. The direct variant has the original 52-line fitting proof and a 79-line resident assignment. Sharing saves three lines at the matched two-goal interface. At the one-goal release interface it adds 76. The existing 123 native lines, 17 runtime Lake lines, 107 proof-package lines and 126 pin/verifier/receipt lines are common. The assignment-only slice therefore costs 6,210 including native, Lake and proof-package source, or 6,336 with the original verification infrastructure. Updated authentication would also be required for adoption. The generated input costs 11,791 bytes. Separate comparison support comprises the package generator, source quotation, replay, 6-line stripped probe and the two patches. The ordinary editor and any SONAME proof stay untouched. [Matched direct delta](default.patch) · [Shared file-command delta](io.patch) · [Authenticated baseline](../../../../../../../resolution-note/repeat/direct-named-set.json)

With Lean 4.36.0-rc2 and GNU AArch64 Linux tools on PATH, run `python3 -B replay.py --kernel` and `python3 -B replay.py --direct --kernel`. Supply `--editor` for a warm selected archive. The driver verifies the full production and proof bindings and the native SHA-256 `739dacf52a5237640f62778ef66c327d8e7481ea81cc3fc8a7aa321955f505c6` against `37d4007d6d4108198e8bcec9aaabc22fa1ce98dd` and distribution `d2591cc91f91c14bfb883272c2eab73471d89c1c`. It hashes all three independently generated source files, compiles the complete affected proof closure and removes its temporary files. [Verifier](replay.py)
