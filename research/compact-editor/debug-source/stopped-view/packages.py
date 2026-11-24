import ctypes,hashlib,random,statistics,struct,subprocess,time,sys
from pathlib import Path

def run(args,**kw): return subprocess.run(args,check=True,capture_output=True,**kw)
def digest(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
tools=['ordinal','copy','slice','put']
order=random.Random(1107)
for name,spare,late,op in [('lib',4096,False,'--add-debug-tag'),('early',4096,False,'--add-debug-tag'),('late',4096,True,'--add-debug-tag'),('listing',4096,True,'--print-needed'),('flags',8,False,'--no-default-lib'),('noflags',8,False,'--no-default-lib')]:
    lib=name in ('lib','flags','noflags')
    source='int answer(void){return 37;}' if lib else '#include <stdio.h>\nint main(void){puts("consumer");return 0;}'
    file=Path(name+'.elf')
    run(['gcc','-x','c','-','-fPIC' if lib else '-fPIE','-shared' if lib else '-pie',*(['-Wl,-z,now'] if name=='flags' else []),f'-Wl,--spare-dynamic-tags={spare}','-o',file],input=source.encode())
    b=bytearray(file.read_bytes())
    hdr=struct.unpack_from('<Q',b,32)[0]
    stride,count=struct.unpack_from('<HH',b,54)
    ((start,size),)=[(p[2],p[5]) for i in range(count) if (p:=struct.unpack_from('<IIQQQQQQ',b,hdr+i*stride))[0]==2]
    first=next(i for i in range(size//16) if struct.unpack_from('<Q',b,start+16*i)[0]==0)
    if late:
        for j in range(first,size//16-1): struct.pack_into('<QQ',b,start+16*j,24,0)
        first=size//16-1
    struct.pack_into('<Q',b,start+16*first+8,133)
    file.write_bytes(b)
    before=digest(file)
    durations={t:[] for t in tools}
    observed={}
    for rep in range(6):
        seq=tools[:];order.shuffle(seq)
        for t in seq:
            out=Path(name+'-'+t)
            args=['./'+t,op,'--output',out,file]
            tm=time.perf_counter()
            proc=run(args)
            if rep: durations[t].append(time.perf_counter()-tm)
            data=out.read_bytes()
            outcome=(digest(out),proc.stdout,proc.stderr)
            if rep==0:
                observed[t]=outcome
                if lib:
                    run([sys.executable,'-c','import ctypes,sys;assert ctypes.CDLL(sys.argv[1]).answer()==37',str(out.resolve())])
                    if name in ('lib','noflags'):
                        row=(21,0) if name=='lib' else (0x6ffffffb,2048)
                        assert data[start:start+16]==struct.pack('<QQ',*row)
                        assert data[start+16:start+16*(first+2)]==b[start:start+16*(first+1)]
                    else:
                        j=next(i for i in range(first) if struct.unpack_from('<Q',b,start+16*i)[0]==0x6ffffffb)
                        expected=bytearray(b)
                        value=struct.unpack_from('<Q',b,start+16*j+8)[0]
                        struct.pack_into('<Q',expected,start+16*j+8,value|2048)
                        assert data==expected
                else: assert run([out.resolve()]).stdout==b'consumer\n' and data==b
            assert observed[t]==outcome and digest(file)==before
    assert len(set(observed.values())) == 1
    print(name,op,'stop',first,'bytes',size,'stdout',observed[tools[0]][1],*[f'{t} {1000*statistics.median(ts):.1f} ms' for t,ts in durations.items()],flush=True)
