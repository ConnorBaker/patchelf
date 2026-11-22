# Elect the DYNAMIC owner independently of a row move

`placedStringPool` now selects the section to encode from `placed.dynamicIdx`. Its optional row index continues to control the search for a cut that preserves initialized table bytes. These are different decisions. Replacing the last SONAME writes the existing row in order. A named object after DT_NULL can nevertheless require a larger DYNAMIC **section**. Before this change, passing no row index selected plain `encodeBody`, and the ordinary command refused with `changed section symbol`. The shared backing encoder already derives the required extent from declared objects and copies the licensed bytes. No new realization or admission check is needed. [Two-line diff](owner.patch)

Applied to c623bb2f5, the change adds and removes two lines in Flags, with no net change to its 1,891 lines or imports. The normal Main source roster consequently stays at 146 modules and 34,735 physical lines (34,657 on d111 plus c623's net 78). The election runs only in `placedStringPool`; earlier ordinary and stored SONAME winners still have priority. With no elected section the caller uses `encodeBody`. With an elected section `encodePathStorage` retains its existing object, file, extent and overlap checks. ADD's separate forward representation still has its own applicability conditions. This trial does not prove sufficient original-source conditions for every command.

The same long counted request was supplied as SONAME, RUNPATH and NEEDED on the same four marked GNU-built files. Both normal `runFlags` entries were executed by the pinned VM. The emitted files were executed directly and their named objects were read through a freshly opened DSO. The following table covers the SONAME edits. [Complete results](results.json.gz)

| Object start relative to DYNAMIC | Bytes | c623 | Joined section size | Loaded object | Exit |
|---:|---:|---|---:|---|---:|
| 159 | 1 | accepted | 160 | 00 | 53 |
| 160 | 1 | refused | 176 | 85 | 53 |
| 176 | 17 | refused | 208 | 95 96 97 98 99 9a 9b 9c 9d 9e 80 81 82 83 84 85 86 | 53 |
| 239 | 1 | refused | 240 | 96 | 53 |

The four RUNPATH and four ADD outputs retained their prior whole-file hashes, including the byte at +160 inside ADD's expanded active table. Each ADD output also loaded the registered provider with `package_observation = 917`. On the address-160 source, changing an earlier DT_SYMBOLIC into a second SONAME gives a fourth newly successful SONAME command. Both SHT_DYNAMIC and PT_DYNAMIC recover the earlier `libsample.so`, then the replacement, and the unchanged `/original/long` RPATH. The declared byte and loaded byte both equal 0x85. The pre-existing duplicate and NEEDED-alias cases retained exact output hashes and ordered names in both views. In all, the two entries gave thirteen byte-identical earlier successes and four new successes, across 34 commands. No whole-suite or universal compatibility result is claimed. [Pinned upstream and d111 observations](../README.md)

Run `python3 replay.py --repo "$PRODUCT_GIT" --c623 "$C623_FLAT" --sdk "$SDK/bin"` with the verified c623 flat Lean prefix, Lean 4.29.1, and the original AArch64 ELF execution environment including the system C compiler. The replay compiles only the changed Flags module, runs normal commands on generated copies, and checks source hashes, destination bytes or preserved sentinels, reopened rows, and the recorded guest observations. It builds a tiny guest provider and uses no native editor build. Combined Flags SHA-256 is `499b32a9f0465195c0bbcb23202108dea9d49a523e00c5c11773444d72970682`.
