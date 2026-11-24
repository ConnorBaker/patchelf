"""Reopen the actual tables and ask GNU readelf to decode each Itanium unwind interval."""
import hashlib
import struct
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"active-storage"))
from terminal_eof import ELF, PAGES, RUNPATH, source, terminal, translate

work=Path(sys.argv[1])
sha=lambda b: hashlib.sha256(b).hexdigest()
for name in ("alpha","ia64","mips","mipsel","powerpc"):
    src=work/name
    src.write_bytes(source(name)); src.chmod(0o755)
    if name not in ("alpha","ia64"): continue
    old=ELF(src.read_bytes())
    previous=old.inspect()
    for case,b in [("original",old.b),("front",translate(old,True)),("terminal",translate(old)),("fixed",terminal(old))]:
        if b is None: continue
        f=work/f"{name}-{case}"; f.write_bytes(b); f.chmod(0o755)
        after=ELF(b); view=after.inspect()
        assert view["needed"]==previous["needed"] and view["symbols"]==previous["symbols"]
        if case!="original": assert view["paths"]==[RUNPATH]
        names=[".plt",".got"]
        if name=="ia64": names+=[".IA_64.pltoff",".opd",".IA_64.unwind",".IA_64.unwind_info"]
        for section in names:
            s=old.named[section]; data=old.body(section)
            assert after.named[section][3]==s[3] and after.body(section)==data
            for page in PAGES: assert old.mapped(s[3],s[5],page)==after.mapped(s[3],s[5],page)==data
        if name!="ia64": continue
        p=next(p for p in after.ps if p[0]==0x70000001)
        base=min(p[3] for p in after.ps if p[0]==1)
        entries=list(struct.iter_unpack("<QQQ",after.mapped(p[3],p[6],8192)))
        pc=old.read("Q",24)[0]
        covers=[(base+a,base+z,base+info) for a,z,info in entries if base+a<=pc<base+z]
        r=subprocess.run(["readelf","-uW",f],capture_output=True,check=True)
        wrong=case in ("terminal","front")
        assert bool(covers)!=wrong and r.stderr.count(b"Invalid offset")==11*wrong
        if case=="original": expected=r.stdout
        if case=="fixed": assert expected==r.stdout
        print(f"ia64 {case} bytes={len(b)} sha256={sha(b)} unwind_rows={len(entries)} entry_matches={len(covers)} warnings={11*wrong} decoded={sha(r.stdout)}")

