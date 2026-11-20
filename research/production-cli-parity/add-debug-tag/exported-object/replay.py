"""Build and execute i386 consumers of an object inside the proposed DT_DEBUG row."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ['assembler','linker','qemu','sysroot','candidate','prior','upstream','work']:
    p.add_argument('--'+key, required=True, type=Path)
a = p.parse_args()
work = a.work.resolve()
work.mkdir()
here = Path(__file__).parent
sha = lambda data: hashlib.sha256(data).hexdigest()

def build(*args):
    subprocess.run(args, check=True, cwd=work)

for source in ['main','provider','reader','exe']:
    build(a.assembler, here/(source+'.S'), '-o', source+'.o')
for name, obj in [('libprobe.so','provider.o'),('libreader.so','reader.o')]:
    build(a.linker,'-shared','--hash-style=both','-soname',name,'-o',name,obj)
for name, obj, lib in [('client','main','probe'),('executable','exe','reader')]:
    build(a.linker,'-o',name,'-dynamic-linker','/lib/ld-linux.so.2','-rpath','$ORIGIN',
          *(['--export-dynamic'] if obj=='exe' else []),obj+'.o','-L.','--no-as-needed','-l'+lib)

def bind(source, executable, slot, declared_tables):
    b = bytearray(source)
    shoff = struct.unpack_from('<I',b,32)[0]
    entsize,count = struct.unpack_from('<HH',b,46)
    sections = list(struct.iter_unpack('<10I',b[shoff:shoff+entsize*count]))
    di,d = next((i,x) for i,x in enumerate(sections) if x[1]==6)
    rows = list(struct.iter_unpack('<II',b[d[4]:d[4]+d[5]]))
    stop = next(i for i,(tag,_) in enumerate(rows) if tag==0)
    if executable:
        i = next(i for i,(tag,_) in enumerate(rows) if tag==21)
        struct.pack_into('<II',b,d[4]+i*8,24,0)  # DT_BIND_NOW, preserving subsequent active rows
    for si,sec in enumerate(sections):
        if sec[1] not in [2,11]: continue
        names = sections[sec[6]]
        for i in range(sec[4],sec[4]+sec[5],16):
            name = names[4]+struct.unpack_from('<I',b,i)[0]
            if b[name:].split(b'\0')[0]==b'oldcell' and slot is not None:
                struct.pack_into('<I',b,i+4,d[3]+stop*8+slot)
                struct.pack_into('<H',b,i+14,di)
        if not declared_tables:
            # Keep bytes, symbol metadata, roots, and both runtime hash tables.
            struct.pack_into('<I',b,shoff+si*entsize+4,1)
    return bytes(b),d[4]+stop*8

def run_guest(dir, exe):
    proc = subprocess.run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(dir),exe],
                          cwd=dir,capture_output=True,timeout=10)
    return dict(status=proc.returncode,stdout=proc.stdout.hex(),stderr=proc.stderr.hex())

records = {}
for executable in [False,True]:
    basename = 'executable' if executable else 'libprobe.so'
    for case,slot,declared in [('normal',None,True),('tag',0,True),('value',4,True),
                               ('next-tag',8,True),('tag-runtime',0,False),('value-runtime',4,False)]:
        key = ('main-cases/' if executable else 'dso-cases/')+case
        srcdir = work/key
        srcdir.mkdir(parents=True)
        data,offset = bind((work/basename).read_bytes(),executable,slot,declared)
        original = srcdir/basename
        original.write_bytes(data)
        original.chmod(0o755)
        if executable: shutil.copy(work/'libreader.so',srcdir/'libreader.so')
        entry = original if executable else work/'client'
        result = dict(source=sha(data),stop_file_offset=offset,source_guest=run_guest(srcdir,entry),editors={})
        for name,exe in [('candidate',a.candidate),('prior',a.prior),('upstream',a.upstream)]:
            outdir = srcdir/name
            outdir.mkdir()
            if executable: shutil.copy(work/'libreader.so',outdir/'libreader.so')
            dst = outdir/basename
            edit = subprocess.run([exe,'--add-debug-tag','--output',dst,original],capture_output=True,timeout=10)
            outcome = dict(status=edit.returncode,stderr=edit.stderr.decode(),output_exists=dst.exists())
            if edit.returncode==0:
                raw = dst.read_bytes()
                outcome.update(output=sha(raw),different_at=[i for i,(x,y) in enumerate(zip(data,raw)) if x!=y],
                               source_slot_after=raw[offset:offset+8].hex(),
                               guest=run_guest(outdir,dst if executable else work/'client'))
            result['editors'][name] = outcome
        assert original.read_bytes()==data
        records[key] = result
print(json.dumps({'source_programs':{f.name:sha(f.read_bytes()) for f in here.glob('*.S')},
                  'tools':{k:sha(getattr(a,k).read_bytes()) for k in ['candidate','prior','upstream','qemu','assembler','linker']},
                  'sysroot_loader':sha((a.sysroot/'lib/ld-linux.so.2').read_bytes()),'cases':records},indent=2))
