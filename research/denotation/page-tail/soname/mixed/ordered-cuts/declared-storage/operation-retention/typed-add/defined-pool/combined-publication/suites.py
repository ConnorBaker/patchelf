"""Replay the existing scripts, exporting the boxed entrypoints for flat imported VM modules."""

import hashlib
import sys
from pathlib import Path

original = Path(sys.argv.pop(1)).resolve()
assert (
    hashlib.sha256(original.read_bytes()).hexdigest()
    == "0f9a8424a0488c52636c3e9786b9ea445032ccf826f7a91941c6bafb5e2e3a99"
)
source = original.read_text()
target = 'ffi = work/"ffi.so"'
insert = """# The direct Lean recompilation and the donor Lake prefix use different C symbol prefixes.
with src.open("ab") as handle:
    for name in ["Patchelf_CLI_readArgumentFile", "Patchelf_Elf_ResolutionCache_accessBytes"]:
        line = ("extern __typeof__(lp_patchelf_"+name+"___boxed) l_"+name+
                "___boxed __attribute__((alias(\\"lp_patchelf_"+name+"___boxed\\")));\\n")
        handle.write(line.encode())
"""
assert source.count(target) == 1
source = source.replace(target, insert + target)
target = 'issue = r.stderr.decode(errors="replace")'
source = source.replace(
    target, target + '\n    (work/(case+".stderr")).write_bytes(r.stderr)'
)
exec(
    compile(source, str(original), "exec"),
    {"__file__": str(original), "__name__": "__main__"},
)
