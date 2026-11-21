"""Rebuild the changed 799 reverse inside the 53-module cold class-setter graph."""
import gzip
import json
import hashlib
import os
from pathlib import Path
import shutil
import subprocess

rev="799efe3a1f77424fc789f32306d92614eef00b1b"

def prepare(base, dest, sdk, cold, blob, modules):
    sha=lambda x:hashlib.sha256(x).hexdigest()
    enrolled=json.loads(gzip.decompress(Path(__file__).with_name("product-facets.json.gz").read_bytes()))
    assert set(enrolled)==set(modules)
    def verify(obj,expected):
        assert set(expected)=={".olean",".ir",".olean.private",".olean.server"}
        for suffix,digest in expected.items():
            assert sha(obj.with_suffix(suffix).read_bytes())==digest,(obj,suffix)
    pending=set(modules)
    done={}
    changed=set()
    (dest/'lean').mkdir(parents=True)
    (dest/'lib').mkdir()
    env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(dest/'lib'))
    while pending:
        ready=sorted(n for n in pending if set(cold[n]['imports'])<=set(done))
        assert ready
        for n in ready:
            rel=Path(*n.split('.'))
            src=dest/'lean'/rel.with_suffix('.lean')
            src.parent.mkdir(parents=True,exist_ok=True)
            src.write_bytes(blob(rev,'lean/'+str(rel.with_suffix('.lean'))))
            old=base/'lean'/rel.with_suffix('.lean')
            assert sha(old.read_bytes())==cold[n]['source']
            dst=dest/'lib'/rel.with_suffix('.olean')
            dst.parent.mkdir(parents=True,exist_ok=True)
            origin=base/'lib'/rel.with_suffix('.olean')
            enrolled_donor=enrolled[n]["donor"]
            verify(origin,enrolled_donor)
            assert enrolled_donor[".olean"]==cold[n]["olean"] and enrolled_donor[".ir"]==cold[n]["ir"]
            if src.read_bytes()!=old.read_bytes() or changed.intersection(cold[n]['imports']):
                changed.add(n)
                subprocess.run([sdk/'lean','--root',dest/'lean','-DwarningAsError=true','-o',dst,src],env=env,check=True)
            else:
                for suffix in ['.olean','.olean.private','.olean.server','.ir']:
                    donor=origin.with_suffix(suffix)
                    if donor.exists():
                        copy = os.link if donor.stat().st_dev == dest.stat().st_dev else shutil.copyfile
                        copy(donor,dst.with_suffix(suffix))
            verify(dst,enrolled[n]["selected"])
            done[n]={'artifactSHA256':sha(dst.read_bytes())}
            pending.remove(n)
    assert changed=={'Patchelf.Elf.MipsRuntime','Patchelf.Elf.ClassPathSlot'},sorted(changed)
    return done
