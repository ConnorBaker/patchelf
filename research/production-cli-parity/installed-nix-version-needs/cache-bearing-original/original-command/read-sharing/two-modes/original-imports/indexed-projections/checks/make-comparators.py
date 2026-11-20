"""Generate comparison-only module names from unchanged d161 and trial sources."""
import argparse
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('d161_sources', type=Path);p.add_argument('trial_sources',type=Path);p.add_argument('out',type=Path)
args=p.parse_args(); old=args.d161_sources; new=args.trial_sources; out=args.out
out.mkdir(parents=True,exist_ok=True)
def frozen(name,newname,bindings):
    s=(old/(name+'.lean')).read_text()
    for before,after in bindings:s=s.replace(before,after)
    (out/(newname+'.lean')).write_text(s)
frozen('ErasedVersionSections','FrozenRoots',[('CacheRoles','FrozenRoots')])
frozen('CrossVersionSections','FrozenNames',[('import ErasedVersionSections','import FrozenRoots'),('CacheRoles','FrozenRoots')])
frozen('LinkedVersionSpans','FrozenSpans',[('import ErasedVersionSections','import FrozenRoots'),('CacheRoles','FrozenRoots'),('CacheFitImage','FrozenFit')])
s=(new/'ErasedVersionSections.lean').read_text()
chunk=(Path(__file__).parent/'collect-nontail.txt').read_text()
s=s[:s.index('private theorem collected')]+chunk+s[s.index('abbrev WordPlan'):]
(out/'NonTailRoots.lean').write_text(s.replace('CacheRoles','NonTailRoots'))
s=(new/'CrossVersionSections.lean').read_text()
(out/'NonTailNames.lean').write_text(s.replace('import ErasedVersionSections','import NonTailRoots').replace('CacheRoles','NonTailRoots'))
