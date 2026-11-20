"""Execute the actual production observations against both frozen checkouts."""
import hashlib
import gzip
import os
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
lean, old, new, static = map(lambda p: Path(p).resolve(), sys.argv[1:])
cases = "none unique0 twozero mixed bothfull empty emptyRel emptyRelrMissing twoRoleAlias relentAbsent relentPresent count0 invalidCount rela relr dual dualSwap firstOnly secondOnly splitSame sameOrigin dualMainChanged dualKinds dualKindsSwap firstAddend emptyPHobject staticUnmapped staticDYN staticInterp staticPhdr zeroVA shadowOnly shadowAddend".split()
pairs = [line.split()[:2] for line in (here/"expected/8101cd11-replay").read_text().splitlines()]
with tempfile.TemporaryDirectory() as workdir:
    work = Path(workdir)
    seed = work/"seed"
    seed.write_bytes(gzip.decompress((here/"real-live.elf.gz").read_bytes()))
    assert hashlib.sha256(seed.read_bytes()).hexdigest() == "68e31504faba5807b9644d0102c2519e2c8a185c950e948b99a8b537e5e1367a"
    subprocess.run([sys.executable, here/"gen.py", work, seed], check=True)
    subprocess.run([lean.parent/"clang","--target=i386-linux-gnu","-c",here/"start.s","-o",work/"emptyPHobject"], check=True)
    subprocess.run([lean.parent/"ld.lld","-m","elf_i386","-T",here/"start.ld","-o",work/"staticUnmapped",work/"emptyPHobject"], check=True)
    binary = bytearray((work/"staticUnmapped").read_bytes())
    assert binary[4096+6] == 42
    binary[4096+6] = 43
    (work/"staticChanged").write_bytes(binary)
    for role, typ, pos, word in [("staticDYN",3,52,1),("staticInterp",2,52,3),("staticPhdr",2,52,6),("zeroVA",2,60,0)]:
        blob = bytearray((work/"staticUnmapped").read_bytes());blob[16:18]=typ.to_bytes(2,"little");blob[pos:pos+4]=word.to_bytes(4,"little")
        (work/role).write_bytes(blob)
    for revision, repo in [("8101cd114e531b410dc2737e61dfe89b7420d137", old), ("45e415098554286db258771169ff51a7f212e3de", new), ("8a124fbf4248b07b9377bc7ff2659c7ce9c703f7", static)]:
        head = subprocess.check_output(["git","-C",repo,"rev-parse","HEAD"],text=True).strip()
        assert head == revision, head
        def run(probe, names):
            paths = [work/name for name in names]
            env = dict(os.environ, LEAN_PATH=str(repo/"lean/.lake/build/lib/lean"))
            return subprocess.check_output([lean,"-DwarningAsError=true","--run",here/probe,*paths],env=env)
        actual = run("Probe.lean", cases)
        assert actual == (here/"expected"/(revision[:8]+"-reads")).read_bytes()
        lines = b"".join((" ".join(pair)+" ").encode()+run("Compare.lean",pair) for pair in pairs)
        assert lines == (here/"expected"/(revision[:8]+"-replay")).read_bytes()
        print(revision[:8], len(cases), "reads,", len(pairs), "retention comparisons passed")
