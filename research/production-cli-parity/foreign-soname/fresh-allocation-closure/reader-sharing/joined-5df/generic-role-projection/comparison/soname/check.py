import hashlib, json, re, sys
from pathlib import Path

base, new = map(Path, sys.argv[1:])
own = Path(__file__).parent
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
def block(f,start,end):
    s=f.read_text()
    s=s[s.index(start):]
    s=s[:s.index(end)]
    s=re.sub(r"^#print axioms .*","",s,flags=re.M)
    return re.sub(r'\s+',' ', re.sub(r'/\-.*?\-/','',s,flags=re.S)).strip()
specs = [
 ('LinkedVerdef','OldLinked','def qualify ','def oldQualify ','\nend ','\nend '),
 ('RuntimeVerdef','OldVersion','def qualify ','def oldQualify ','\nend ','\nend '),
 ('SonameRelocations','OldRelocs','private theorem extents_frame','private theorem old_extents_frame','\nend ','\nend '),
 ('StoredSonameSource','OldPublic','structure Prepared','structure Prepared','/-- Both','structure Command'),
 ('StoredSonameCommand','OldPublic','structure Command','structure Command','theorem command_useful','\nend '),
]
validated=[]
for b,o,p,q,be,oe in specs:
    baseline=base/(b+'.lean')
    a=block(baseline,p,be)
    z=block(own/(o+'.lean'),q,oe)
    for before,after in [
      ('old_extents_frame','extents_frame'), ('oldQualifyRelocations','qualifyRelocations'),
      ('oldQualify','qualify'),('BaselineAction.ActionReadback v src plan.words (sonameRequest · text)','Soname.RoleReadback v src plan.words text'), ('BaselineAction.qualifyRoles','Soname.qualifyRoles')]:
        z=z.replace(before,after)
    assert a==z,(b,a[-150:],z[-150:])
    validated.append([b,o,sha(baseline)])
report=dict(baseline_comparison=validated,candidate_sources={},comparison={})
for m in ['StoredSonameSource','StoredSonameCommand','SonameProjection','LinkedVerdef','RuntimeVerdef','SonameRelocations','SonameReadback']:
    f=new/(m+'.lean')
    if f.exists(): report['candidate_sources'][m]=sha(f)
for f in sorted(own.glob('*.lean')):
    obj=f.with_suffix('.olean')
    report['comparison'][f.stem]=dict(source=sha(f),artifact=sha(obj),physical=len(f.read_text().splitlines()),nonblank=sum(bool(i.strip()) for i in f.read_text().splitlines()))
print(json.dumps(report,indent=2))
