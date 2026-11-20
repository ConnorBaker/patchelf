"""Ablate two PHT placements on the same edited ELF. Both keep linked section VAs."""
import argparse
import hashlib
import json
import os
import struct
import subprocess
from pathlib import Path
from shutil import copyfile

def edited_table(data, page, policy):
    header = list(struct.unpack_from('<16sHHIQQQIHHHHHH', data))
    assert header[1:3] == [2,62]
    phoff, width, count = header[5], header[9], header[10]
    rows = [list(struct.unpack_from('<II6Q',data,phoff+i*width)) for i in range(count)]
    first = next(row for row in rows if row[0] == 1)
    low = first[3] - page
    table_size = (count+1)*width
    if policy == 'file-hole':
        off = (first[5]+7)//8*8
        assert off+table_size <= 4096 and not any(data[off:off+table_size])
        start = 0
        target = bytearray(data)
    else:
        start = off = (len(data)+page-1)//page*page
        target = bytearray(data) + bytes(off+table_size-len(data))
    extent = off+table_size-start
    for row in rows:
        if row[0] == 6:
            addr = low+off-start
            row[2:7] = [off, addr, addr, table_size, table_size]
    rows.insert(rows.index(first),[1,4,start,low,low,extent,extent,page])
    header[5],header[10] = off,len(rows)
    struct.pack_into('<16sHHIQQQIHHHHHH',target,0,*header)
    for i,row in enumerate(rows):
        struct.pack_into('<II6Q',target,off+i*width,*row)
    return target

def main():
    parser = argparse.ArgumentParser()
    for field in ('baseline','fixtures','qemu','sysroot','strip','host-libs','out'):
        parser.add_argument('--'+field,type=Path,required=True)
    args=parser.parse_args()
    args.out.mkdir()
    records=[]
    for page in (4096,8192,65536):
        fixture=args.fixtures/('main-no-pie' if page==4096 else 'main-no-pie-rpath')
        seed=args.out/('seed-'+str(page))
        request=['--set-rpath','0'*800,'--output',seed,fixture]
        if page!=4096: request=['--page-size',str(page),*request]
        subprocess.run([args.baseline,*request],check=True)
        for policy in ('file-hole','end-of-file'):
            image = args.out/(policy+'-'+str(page))
            image.write_bytes(edited_table(seed.read_bytes(),page,policy)); image.chmod(0o755)
            def guest(f):
                r=subprocess.run([args.qemu,'-L',args.sysroot,'-E','LD_LIBRARY_PATH='+str(args.fixtures),f],capture_output=True)
                return dict(exit=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode())
            before=guest(image)
            stripped=image.with_suffix('.strip');copyfile(image,stripped);stripped.chmod(0o755)
            r=subprocess.run([args.strip,stripped],env={'PATH':os.defpath,'LD_LIBRARY_PATH':str(args.host_libs)},capture_output=True)
            after=guest(stripped)
            assert r.returncode==0
            assert (before['exit'],after['exit']) == ((46,127) if policy=='file-hole' else (127,255))
            records.append(dict(page=page,policy=policy,sourceSHA=hashlib.sha256(seed.read_bytes()).hexdigest(),
                                before=before,after=after,strip=r.stderr.decode()))
    (args.out/'controls.json').write_text(json.dumps(records,indent=2)+'\n')
if __name__=='__main__':
    main()
