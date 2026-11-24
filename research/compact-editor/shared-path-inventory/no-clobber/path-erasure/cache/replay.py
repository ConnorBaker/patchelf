"""Observe path priority, cache lifetime, mtime and a running GNU loader."""
import hashlib, json, os, shutil, struct, subprocess, sys
from pathlib import Path

tests, work, reference, *commands = sys.argv[1:]
sys.path.insert(0,tests)
from resolution_note import NOTES
from comparison import sections
Path(work).mkdir(exist_ok=True)
os.chdir(work)

def run(argv, **opts):
    return subprocess.run(argv, capture_output=True, text=True, **opts)

def compile(argv, source):
    run(['cc','-fuse-ld=bfd','-x','c','-',*argv], input=source, check=True)

def digest(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()

def rows(f):
    data = f.read_bytes()
    tab, = (s for s in sections(data)[2] if s[1] == 6)
    result = []
    for off in range(tab[4],tab[4]+tab[5],tab[9]):
        tag, val = struct.unpack_from('<QQ',data,off)
        if not tag: break
        result.append((tag,val,off))
    return result

def observe(f):
    name = str(f.resolve())
    proc = run([probe,name],env=os.environ | {'LD_LIBRARY_PATH': str(override)},check=True)
    lines = proc.stdout.splitlines()
    notes = [line[6:] for line in lines if line.startswith('cache ')]
    named = '.note.nixos.ldcache' in run(['readelf','-SW',name],check=True).stdout
    assert bool(notes) == named
    return {'tags':[tag for tag,_,_ in rows(f) if tag in (15,29)],'cache':notes,
            'provider':int(lines[-1]),'named_cache':named}

provider = 'libcache-path-control.so'
linked = Path('linked').resolve()
override = Path('override').resolve()
for directory, value in [(linked,37),(override,71)]:
    directory.mkdir(exist_ok=True)
    compile(['-fPIC','-shared','-nostdlib',f'-Wl,-soname,{provider}','-o',directory/provider],
            f'int winner(void) {{ return {value}; }}')
subject = Path('subject.so')
compile(['-fPIC','-shared','-nostdlib','-x','none',linked/provider,
         f'-Wl,--disable-new-dtags,-rpath,{linked}','-o',subject],
        'extern int winner(void); int call(void) {return winner();}')
probe = Path('probe').resolve()
compile(['-ldl','-o',probe],NOTES + """
int main(int argc, char **argv) {
    void *dll=dlopen(argv[1],RTLD_NOW);
    int (*f)(void)=dll ? dlsym(dll,"call") : NULL;
    if (!f) return 1;
    dl_iterate_phdr(notes,argv[1]);
    printf("%d\\n",f());
    return 0;
}
""")
cached = Path('cached.so')
run([reference,'--build-resolution-cache','--output',cached,subject],check=True)
assert observe(cached)['tags'] == [15] and observe(cached)['provider'] == 37
assert len(observe(cached)['cache']) == 1
# BUILD declines to create a note on a pathless file. Remove precisely the path
# row, preserving the earlier minted note, NEEDEDs and all other active rows.
for src,dest in [(cached,Path('stale.so')),(subject,Path('plain.so'))]:
    data=bytearray(src.read_bytes())
    active=rows(src)
    at, = [off for tag,_,off in active if tag == 15]
    end=active[-1][2]+16
    data[at:end]=data[at+16:end]+bytes(16)
    dest.write_bytes(data)
stale, plain = Path('stale.so'),Path('plain.so')
old_cache=observe(cached)['cache']
assert observe(stale) == {'tags':[],'cache':old_cache,'provider':71,'named_cache':True}
cases=[
    ('tag-only',cached,['--shrink-rpath','--remove-rpath','--set-rpath','ignored'],[29],True,71,True),
    ('force-noop',cached,['--force-rpath','--shrink-rpath'],[15],True,37,False),
    ('missing-remove',stale,['--remove-rpath','--set-rpath','ignored'],[],False,71,True),
    ('missing-shrink',stale,['--shrink-rpath','--remove-rpath'],[],False,71,True),
    ('missing-noop',plain,['--remove-rpath'],[],False,71,False),
]
receipt={'reference_sha256':digest(reference),'inputs':{},'commands':{}}
for src in [subject,cached,stale,plain]:
    receipt['inputs'][str(src)]={'sha256':digest(src),'original':observe(src)}
for spec in commands:
    label,tool=spec.split('=',1)
    receipt['commands'][label]={'sha256':digest(tool),'cases':{}}
    for key,src,flags,tags,note,value,writes in cases:
        f=Path('in-place.so')
        shutil.copy(src,f)
        os.utime(f,ns=(1_000_000_000,1_000_000_000))
        r=run([tool,'--print-rpath','--no-clobber-old-sections',*flags,f])
        changed=f.stat().st_mtime_ns != 1_000_000_000
        obs=observe(f)
        ok=r.returncode==0
        if label != 'selected' or key in ('force-noop','missing-noop'):
            assert ok and obs == {'tags':tags,'cache':old_cache if note else [],
                'provider':value,'named_cache':note} and changed==writes,(label,key,r,obs,changed)
        else:
            assert r.returncode == 1 and 'requires SET or ADD' in r.stderr
            assert digest(f)==digest(src) and not changed
        assert r.stdout == (str(linked) if src==cached else '')+'\n'
        receipt['commands'][label]['cases'][key]={'flags':flags,'status':r.returncode,
            'stdout':r.stdout,'stderr':r.stderr,'changed_mtime':changed,
            'same_bytes':digest(f)==digest(src),'output_sha256':digest(f),'result':obs}
print(json.dumps(receipt,indent=2))
