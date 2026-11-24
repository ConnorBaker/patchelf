# What a caller sees while patchelf consumes its arguments

Three alternative interpretations of options gave exactly the selected command's observed results on 68 invocations of one relocatable GNU package. A table with explicit steps, a table of continuations and a variant sharing six flags all preserved where a command stops, which earlier effects are visible, what the running package loads and what bytes it leaves on disk. These are finite observations. They cover nine watched paths and one Linux/glibc architecture. The matrix activates four of the six grouped switches. Direct activation of `--print-soname` and `--add-debug-tag` falls outside these 68 cases. [Per-field comparison](comparison.json) · [All selected observations](selected.json.gz) · [Executed controls](matrix.py)

| AArch64 command | Main.lean SHA-256 prefix | Native SHA-256 prefix | Exact rows against selected |
| --- | --- | --- | --- |
| Selected at `6e2c9c9f8` | `ea763fbe1088` | `262628ddedc5` | 68 |
| Step table | `c99929cc8de3` | `f32bab5071f6` | 68 |
| Continuation table | `c3be08b78f61` | `e79c7da1d4cf` | 68 |
| Grouped flags | `5f2871dafc34` | `7800fde13c52` | 68 |
| C++ at `2b4b49d36` | upstream source below | `797e913b61eb` | 43 |

The C++ comparator agreed on status, reopened metadata and process results in all 68 cases. Its complete status and output streams matched in 55. Eleven help, no-argument or version rows exposed the different built-in banners. The other two used the denied writer. C++ printed `patchelf: open: Permission denied`, while Lean also identified errno 13 and the filename. Twelve successful edits gave different file digests. Both editors agreed in every row on existence, mode, inode retention and whether the file was created or its mtime changed. The standalone C++ compile below uses the source's fallback version banner `patchelf`. [Complete upstream observations](cpp.json.gz) · [Upstream option interpretation and completion guards](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3113-L3294)

- Help before a missing response path completed successfully. A missing response or duplicate rename-map entry *before* help instead gave its own error. A positional missing filename did not prevent subsequent help. A required operand could consume the literal word `--help` as a RUNPATH. The editor then completed successfully while the edited program failed to find its provider. [Option timing in the selected source](../../../../editor/Main.lean#L88) · [Named cases and exact argv bytes](matrix.py)
- Setting RUNPATH twice printed the original path and elected the last requested directory. The executable returned 91 with the alternate provider and 73 when the final path named its original provider. Direct and response-file paths containing the literal byte ff both selected 91. A leading dash in the path and a non-UTF-8 filename also survived the public native entry. Reversing two replacements of the same dependency changed the emitted NEEDED to the other name. Replacing it with the literal name `@replacement` made the process request that exact name. [Package and readers](matrix.py) · [GNU linker inputs](../../plain-output/gnu-packages/fixtures.sh) · [Maintained response and option controls](../../../../editor/tests/comparison.py#L255)
- Repeating the same input with ABI print and set produced `System V` then `Linux`. A valid executable followed by an ordinary relocatable object printed the first ABI and changed the executable before erroring. Reversing the arguments produced no output or change. Asking to publish two inputs to one nonempty destination failed before the first missing-input read. A later unrecognised ABI preserved stdout from the preceding ABI print and left the sentinel destination untouched. A matching identity rename attempted to write the read-only DSO, while a missing-symbol identity map succeeded there without a write. [Raw effects](selected.json.gz) · [Selected file publication](../../../../editor/Main.lean#L350) · [Earlier syscall-order control](../../plain-output/gnu-packages/multi_input.py)

## Replay

Use a non-root Linux account so mode 0555 denies the requested write. GNU cc 13.3.0 and binutils 2.42 on Ubuntu AArch64 linked the package. Each observation runs with a fixed process name, C locale, cleared library and patchelf debug overrides, a fixed initial mtime and umask 027 for the editor. Both the package and its alternative supplier are rebuilt in private temporary directories. Every guest starts a fresh process. The ordinary GNU object used as a second input remains a valid relocatable object. [Package recipe and capture](matrix.py)

From the selected research checkout, build the pinned comparator in a private directory. A built selected or candidate editor can then be passed by absolute path. The script removes its own generated fixtures.

```sh
repo=$PWD
scratch=$(mktemp -d)
mkdir "$scratch/upstream"
for file in patchelf.cc patchelf.h elf.h; do
  git show "2b4b49d36:src/$file" > "$scratch/upstream/$file"
done
(cd "$scratch" && c++ -std=c++17 -O0 -D_FILE_OFFSET_BITS=64 upstream/patchelf.cc -o cpp)
obs="$repo/research/compact-editor/argv-table/observations"
python3 "$obs/matrix.py" "$scratch/cpp" "$scratch/cpp" "$scratch/upstream.json.gz"
python3 "$obs/matrix.py" "$selected" "$scratch/cpp" "$scratch/selected.json.gz"
python3 "$obs/matrix.py" "$candidate" "$scratch/cpp" "$scratch/candidate.json.gz"
python3 "$obs/compare.py" "$scratch/selected.json.gz" "$scratch/upstream.json.gz" "$scratch/candidate.json.gz"
rm -r "$scratch"
```

Each command and common reader result records the exit status, stdout hex and stderr hex. `guest` stores those same fields for the package process. In `files`, an existing path records the final digest, mode, whether its original inode survived and whether its mtime changed or the file was created. Argv elements are hexadecimal byte strings. The combined comparison requires all candidates to reproduce *every* observed field of the selected native. [Comparison program](compare.py)
