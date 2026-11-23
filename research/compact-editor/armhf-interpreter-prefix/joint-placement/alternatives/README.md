# Three ordinary callers for the i386 package

The selected design lets each ordinary operation ask for readable storage. Interpreter SET can succeed on its own, then RUNPATH SET can extend the same final read-only LOAD. The i386 command uses one additional LOAD and emits 8,608 bytes. Two research callers compute both requested observations together and can also run the package. Reusing the old string pool saves 27 file bytes on the unmarked input, costs more implementation, and loses valid commands on other inputs. [Selected allocator](../../../../../editor/Editor/Dynamic.lean) · [Selected caller tests](../../../../../editor/tests/i386_paths.py) · [Original fixture, upstream command and independent readers](../README.md)

| Realization | Final interpreter offset | Final string pool | File bytes | Ordinary Main import cone, physical Lean lines |
| --- | ---: | --- | ---: | ---: |
| Reuse released pool | 548 | 8,480–8,581 | 8,581 | 2,396, +59 on 8f69129c |
| Reserve two adjacent payloads | 8,581 | 8,480–8,581 | 8,608 | 2,399, +62 on 8f69129c |
| Share allocation between ordinary operations | 8,480 | 8,507–8,608 | 8,608 | 2,384, +12 on 9287511d |

All three preserve the named, segment-file and LOAD-backed interpreter text, the original ordered libc dependency, the new linked/mapped RUNPATH, and the measured i386 package execution. The released slot lies in the pre-existing RX LOAD. The two other layouts put the interpreter in a new R LOAD. A reader of the file coordinates or executable permission distinguishes them. Each total counts ten unique Lean imports including Main. Each command also has the same 33 lines of native output code. The selected parent already contains an independent 35-line net change for loader-adjusted DYNAMIC values. The two research builds predate that change. Their line totals are measured on the stated trees and their coverage excludes the later startup correction. [Released change](released.patch) · [Adjacent change relative to released](adjacent.patch) · [Native i386 results](results.txt)

Both research callers run the ordinary interpreter operation first. On a pure refusal they reserve storage for the future absent RUNPATH or RPATH, construct an actual intermediate whose active names and retained numeric entries match the original, then insert the dynamic tag. They re-elect the final dynamic image, original object reads and all four executable interpreter readings through `Interpreter.validate`. They compare original memory subscribers through the final file bytes and check a sufficient page-origin condition. Each original LOAD must keep its file offset, declared lengths, VA and flags. Appended LOADs must be disjoint on the source-compatible page sizes. This can exclude admissible layouts. It also excludes some changes to offsets a reader could never distinguish. These callers provide checked successful outputs and finite original-file controls. They have no general original-file success theorem for the compound request. [Actual declarations](released.patch) · [Changed resource election](adjacent.patch)

The first caller passes original memory readers into the election and tries the released interval's origin and its first suitably aligned unobserved span. It never searches each byte of the pool. Final comparison traverses the subscribed spans once for the joint check. The second caller places the concatenated grown pool and interpreter with the ordinary allocator, narrows the linked SHT extent and DT_STRSZ to the dynamic prefix, and assigns the disjoint suffix to the interpreter. It still checks conservation from the original file at the end. When the requested string is already stored as `libc.so.6`, the first approach fails to release the old pool. The second succeeds at 8,581 bytes. The selected ordinary operations retain the original 74-byte pool and consume 8,507 bytes. The stored-name test supplies libc independently through LD_LIBRARY_PATH because this particular RUNPATH names a file. [Checks and guest construction](check.py) · [Measured offsets](results.txt)

**A released semantic owner can leave live physical readers.** A genuine R_386_RELATIVE record points at the second byte of the old string pool. The i386 main program follows that relocated pointer and returns its second byte. Its first byte, `l`, agrees with the byte the proposed pathname would supply. The next byte is `Q`. Original-source enrollment makes the released constructor choose file offset 564, preserving guest exit 81. The adjacent and selected constructors put the interpreter elsewhere and also preserve 81. A disjoint pointer control preserves exit 76. Marking the whole old pool with a local STT_OBJECT forces the released constructor to refuse. Both other commands preserve all 74 bytes and run. [Fixture edits and assertions](check.py) · [All file digests](results.txt)

Two predecessor ablations measured the loss directly. Looking for a slot from staged observations alone and keeping the final original-origin byte check refused the feasible overlapping input. Omitting the final original-origin comparison as well chose 548, returned success, and passed the requested interpreter and path readings. The actual guest returned 105, the code for the replacement byte `i`. Its emitted SHA-256 was `04e50408a460d25533090e07d0df1e6b4434f220855656c42c65c8a4a266d395`. The changed original remains generated by the same overlap case in the replay. [Original-to-published reader construction](check.py) · [Earlier independent unconditional-placement control](../replay.py)

**Output order is part of the comparison.** Successful `--print-interpreter --print-rpath --print-needed` calls print the old interpreter, the empty old path and then libc. A rejected interpreter prints just the old interpreter and preserves the destination sentinel. The research routes reject intervening shrink, remove-path, add-path and active stack writes. In the released prototype an unnecessarily strong stack guard also refuses simultaneous `--print-execstack --set-execstack`. Ordinary command semantics print and suppress that mutation. The adjacent prototype and selected command correctly print the old interpreter, empty path, `execstack: -` and libc. Looking ahead also means a preflight failure for the future path is reported as the earlier interpreter failure. These research callers supply no equivalence across all inputs or flag combinations. [Actual Main diff](released.patch) · [Stack correction](adjacent.patch)

On the 16 pinned `no-rpath-prebuild` originals the two research callers retain three byte-identical former successes (amd64, armhf and kfreebsd-amd64) and admit armel, hurd-i386, i386, kfreebsd-i386 and s390. Eight still refuse before publication with `uninspected interpreter memory readers`. This corpus checks command status, output sentinel and final path readings. Native assertions in this packet use the i386 guest only. The construction does not imply loader parity on the other OS/architecture pairs. [Corpus results, released then adjacent](corpus.txt) · [Originals](../../../../../tests/no-rpath-prebuild/)

## Reproduction

Build in a temporary directory using Lean 4.29.1. The second patch applies to the first. It changes the placement and its caller in the same files. The check imports the independent readers from the parent packet and requires the genuine i386 loader at both interpreter spellings and libc exclusively in `/foo` under the guest root. The parent replay records the guest library digests.

```sh
src=$(git rev-parse --show-toplevel)
packet="$src/research/compact-editor/armhf-interpreter-prefix/joint-placement/alternatives"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
git -C "$src" archive 8f69129c26ad832b399e1e7f49fe09a84e2038bb editor | tar -xC "$scratch"
(cd "$scratch" && patch -p1 --fuzz=0 < "$packet/released.patch")
(cd "$scratch/editor" && lake build patchelf)
cp "$scratch/editor/.lake/build/bin/patchelf" "$scratch/released"
(cd "$scratch" && patch -p1 --fuzz=0 < "$packet/adjacent.patch")
(cd "$scratch/editor" && lake build patchelf)
python3 "$packet/check.py" --source "$src/tests/no-rpath-prebuild/no-rpath-i386" \
  --qemu "$QEMU_I386" --guest "$GUEST_ROOT" --released "$scratch/released" \
  --adjacent "$scratch/editor/.lake/build/bin/patchelf" --selected "$SELECTED"
```

The measured binaries were `a8656576531d707fe6f946564897205fe6c4f55ea7c638b4c07e2cf6fadedca7` (released), `4b278dee2f28d982193d6b5cced54f9b3c808bcb848061e6ab63725751f505a5` (adjacent) and `232a452b309b3576a4a30f8784409df413b4d0341adb3f12ca2c33cc3f62826a` (selected). Only small source patches, the reader controls and observations are retained. [Results](results.txt)
