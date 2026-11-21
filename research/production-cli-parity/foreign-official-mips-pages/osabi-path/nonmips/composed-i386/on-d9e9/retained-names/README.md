# The original name can end at EI_OSABI

On the 8cc grouped i386 writer, a real original-to-final four-tag check catches a SONAME whose mapped spelling changes when EI_OSABI is written. The same command accepts a changed DEPAUDIT or AUXILIARY spelling. These inputs have an existing RPATH. They lie outside the earlier pathless-insertion proof family. [Independent native 8cc, d9e9 and upstream comparison](../native/aliases.json.gz)

All six controls start with the upstream i386 no-RPATH executable. They preserve its active NEEDED spelling, symbol names and version requirement spellings by shifting their string indices to the same original text in the mapped pool. The section-linked pool has separate file backing. A new RPATH uses the existing suffix `.6`. The newly introduced name row has index zero; its mapped pool begins at ELF identification byte 7 or 8. The named pool begins with zero in both layouts. This constructs a difference between loader and section coordinates without assigning a physical section to header byte 7. [Fixture construction](fixtures.py)

For `--set-os-abi linux --force-rpath --set-rpath .6`, every success changes exactly byte 7 from 0 to 3. Both allocated i386 roles (main and opened object) then read the bytes `[3]` at origin 7; the named role still reads the empty string. All three roles read empty at origin 8. Actual fresh reads use independently elected tables and pools. No guest execution or successful auditor/filter initialization is established for these constructed inputs. [Role observer](Audit.lean) · [VM receipts](results.json)

| Original tag | 8cc, origin 7 | Proposed fix, origin 7 | Both, origin 8 |
| --- | --- | --- | --- |
| SONAME | Refuses | Refuses | Success |
| DEPAUDIT | Publishes changed mapped name | Refuses | Success |
| AUXILIARY | Publishes changed mapped name | Refuses | Success |

`setClassOsAbi` checks the header byte against the PHT, SHT and physical section/segment ownership. A normal LOAD may map byte 7. The path action reads the already staged bytes. Publication's existing `checkPathStringRoles` compares original and final ordered NEEDED, SONAME, RPATH and RUNPATH readings and catches the SONAME change. The other two tags are excluded by `stringRefTag` and included by `pathStringTag`. [Pinned Flags source and original i386 stage](../product.patch)

The isolated 7a632c23117521b3936437bf9f056ea0cfe9d372 proposal adds 17 lines to the i386 branch. It uses the nine-tag `pathRoleStrings` reader on the original and cache-adjusted files and compares the ordered nonpath subsequences in the named, main and opened-object roles. Both reads must succeed. It retains the existing path, object and relocation checks. In this grouped ELF32 branch the later `retainStartupTable` is identity by its class check, and no interpreter operand is admitted. Every prior ordinary i386 control retains its exact output, diagnostics and destination mode. [Patch](product.patch) · [Comparison driver](replay.py)

The proposal was VM-tested on Lean 4.29.1 using the two changed modules (Flags and Main) atop the [verified 8cc graph](../selected.json.gz). Run `python3 replay.py --lean /path/to/lean --original-lib /path/to/8cc/lib --corrected-lib /path/to/7a63/lib`. The driver executes both ordinary Main entry points and compares the results with the receipt; it also rechecks the previous 13 cases. The independent native run cited above concerns the earlier 8cc executable.
