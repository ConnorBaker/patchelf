"""Reuse the selected NODEFLIB verification, changing only its compared native and single source delta."""
from pathlib import Path

here = Path(__file__).resolve().parent
prior = here.parent/"shared-path-inventory/no-clobber/qualified/shared/nodeflib/proofs.py"
s = prior.read_text()
source = '        for name in release[\'sources\']:'
assert s.count(source) == 1
s = s.replace(source, f'        subprocess.run(["git","apply",{str(here/"header.patch")!r}],cwd=dest,check=True)\n'+source)
base = "7191196aa27d03d6558fcc61a92210c07d164ac556e6dd1fb9421fe26c1d33f1"
assert s.count(base) == 1
s = s.replace(base, "ac8814dc617f639fdc3154fb9b092c45acffd66e319ab7b4490437f8a466038f")
exec(compile(s,str(prior),"exec"),{"__file__":str(prior),"__name__":"__main__"})
