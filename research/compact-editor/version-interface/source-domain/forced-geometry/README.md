# From a RUNPATH row to the forced RPATH intermediate

All four captured auditwheel inputs admit a source-derived image for the ordinary first edit. Each original selects an active RUNPATH. The public SET writes the RPATH tag first and replaces the private prefix of the original pathname in the existing string pool. The source determines the resulting DYNAMIC rows, section and program owners, LOAD, string-table pointer and size. The constructor returns the string pool at the original elected file extent after both assignments. The intermediate ELF matched the ordinary SET byte for byte on all four wheels. [Actual combined argv and package observations](../README.md) · [Row theorem and source constructor](ForcedGeometry.lean) · [Independent file comparison](Probe.lean)

| Source | NEEDED retained | Tag position | Pool assignment |
| --- | ---: | ---: | ---: |
| Default, fresh hashed dependency name | 2 | 65024 | 898 + 99 bytes |
| Default, resident hashed dependency name | 2 | 65024 | 951 + 102 bytes |
| Single dependency, fresh hashed name | 1 | 65200 | 649 + 98 bytes |
| Single dependency, resident hashed name | 1 | 65200 | 702 + 101 bytes |

Each intermediate has one RPATH and zero RUNPATH rows. Each original yielded four refusals when we proposed a terminating tag, an offset one byte inside the row, a second DT_STRTAB owner, or a second write overlapping the DYNAMIC table. The original pathname contains a temporary directory, so its length can vary between runs. The probe obtains both assignments from the ordinary retirement and assignment functions on the original. It reads the independently produced intermediate for the final byte comparison. [Executable cases](Probe.lean) · [Fixture preparation](../forced-stage/prepare.py)

`changedLiveRowTable` takes one original complete live row and the wire representation of its replacement. Both tag and index may change. It proves the resulting list is Lean's `List.modify` at that ordinal followed by the same terminator, including its operand. The source adapter specializes this to a changed tag and retained index. It requires an active whole row, an in-bounds second assignment disjoint from the declared DYNAMIC extent, unchanged pointer/size ownership, and permission for the actual owner and mapping queries. It allows arbitrary numbers of other live NEEDED entries. It constructs the target image by applying the original directory law, byte-range frame and stages of the ordinary image decoder. The package-level proof must separately establish the path request, name and object readings, and later dependency edit on that intermediate. [Geometry code](ForcedGeometry.lean) · [Directory and owner transport](../../../../../editor/proofs/NeededGeometry.lean) · [Original query frame](../../../../../editor/proofs/Local.lean)

The standalone proof adds **129 Lean lines** on the grouped `2c2fb4768` proof package. If both numeric and retag proofs ship, a checked shared version adds **107 Lean lines**. Moving the general law into DynamicPrefixProof and deriving its old `changedValueTable` statement from it grew that proof module from 385 to 399 lines. The remaining source adapter takes 93. Both original clients, the NODEFLIB proof and NeededGeometry, compiled against the original statement. In this factoring trial we used the later `178cc6de9` editor, which changes the pool scanner. The four probes and the fresh kernel check passed there as well. These costs cover geometry. The 25-line probe and 21-line source factoring experiment are separate reproducibility inputs. The ordinary command incurs zero lines. [Repeatable factoring transformation](factor.py) · [Prior numeric client](../../../../../editor/proofs/NeededGeometry.lean) · [FLAGS client](../../../../../editor/Editor/DynamicPrefixProof.lean)

To check the standalone module, build `editor/proofs` at `2c2fb4768` and generate the four package directories with the adjacent forced-stage recipe. From the repository root, set `packages` to their absolute parent path and run the following in Bash. The compiler and kernel checker come from the editor's pinned toolchain.

```bash
proof=research/compact-editor/version-interface/source-domain/forced-geometry
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$proof/ForcedGeometry.lean" "$proof/Probe.lean" "$work"
(cd editor && lake -d proofs build)
leanbin=$(cd editor && lake env lean --print-prefix)/bin
export LEAN_PATH="$work:$(cd editor && lake -d proofs env printenv LEAN_PATH)"
(cd "$work" && "$leanbin/lean" -DwarningAsError=true -o ForcedGeometry.olean ForcedGeometry.lean &&
  "$leanbin/leanchecker" --fresh ForcedGeometry &&
  "$leanbin/lean" -DwarningAsError=true --run Probe.lean "$packages"/default-{fresh,resident} "$packages"/single-{fresh,resident})
```
