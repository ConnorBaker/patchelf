# ELF row offsets on the same interpreter and stack operations

Starting with Git `38f2f16ec`, `record.patch.gz` reconstructs the compared versions of Header, Interpreter, and Stack. The other two patches replace only the representation of row field offsets. From any checkout containing that commit, run `python3 replay.py` with Lean 4.29.1 and leanchecker on PATH. The script regenerates the changed sources and runs both fresh kernels in a temporary directory. It needs no native binary.

| Representation | Header | Interpreter | Stack | All Lean | Lean + C | Three compared sources, UTF-8 bytes |
|---|---:|---:|---:|---:|---:|---:|
| Seven-field record | 380 | 242 | 93 | 2,145 | 2,178 | 37,105 |
| Named offsets | 369 | 240 | 93 | 2,132 | 2,165 | 37,222 |
| Class picks inline | 362 | 240 | 93 | 2,125 | 2,158 | 36,715 |

All three use the same endian scalar encoder. The inline version repeats layout constants at read and write sites. The named functions share each offset and remove the two local row records in the interpreter. The totals include the 905-line Dynamic and 167-line Main present at measurement. Test, SDK and proof-replay sources have separate scope.

`Same.lean` compares the original decoded entry for an arbitrary effectful field reader, the complete eight interpreter metadata assignments plus arbitrary extension, the two LOAD-size assignments, and both stack offsets. The laws quantify over class, byte order, field values and payloads. Class and row-kind case analysis closes each equality by reduction. The input to the remaining edits is therefore identical, including the order of field reader failures. These are local representation equalities; the existing interpreter and stack source-success theorems were also recompiled on each alternative.

At measurement time both alternate interpreters compiled over the same normal Dynamic interface. GNU AArch64 `as -mabi={lp64,ilp32} -E{L,B}` and matching GNU `ld -shared -z noexecstack` produced four DSOs with a declared interpreter. All three implementations emitted byte-identical complete files on same, equal-width, shorter, and longer interpreter SET and stack SET (20 successful outputs per representation). The portable proof replay covers the wire-level equalities independently of these finite runs.
