import hashlib
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
import time

def run(argv, **kw):
    return subprocess.run(argv,check=True,capture_output=True,**kw).stdout

def measurements(trees):
    records={}
    repetitions={'one':40000,'early':1500,'nix':2200,'long':80}
    for kind,count in repetitions.items():
        ns=[[] for _ in trees]
        sums=set()
        for r in range(8):
            for j in range(len(trees)):
                i=((j if r%2 else -j)+r)%len(trees)
                a,b=map(int,run([trees[i]/'.lake/build/bin/bench',kind,str(count)]).split())
                if r: ns[i].append(a)
                sums.add(b)
        assert len(sums)==1
        records[kind]={'samples_total_ns':ns,'median_ns_per_call':[round(median(q)/count,1) for q in ns],'iterations':count,'sum':sums.pop()}
    with tempfile.TemporaryDirectory(prefix='splitter-guest-') as t:
        d=Path(t)
        lib=d/'libfound-split.so'
        run(['cc','-shared','-fPIC','-nostdlib','-Wl,-soname,'+lib.name,'-x','c','-','-o',lib],input=b'int probe(void){return 37;}')
        target=d/'consumer.so'
        store='/nix/store/23456789abcdefghijklmnopqrstuvwx-provider/lib'
        for kind,dirs in [('one',[str(d)]),('early',[str(d)]+[store]*32),('nix',[store]*4+[str(d)]+[store]*3),('long',[str(d)]+[store]*256)]:
            run(['cc','-shared','-fPIC','-nostdlib','-x','c','-','-x','none','-L'+str(d),'-l:'+lib.name,'-Wl,-rpath,'+':'.join(dirs),'-o',target],
                input=b'extern int probe(void); int test(void){return probe();}')
            times=[[] for _ in trees]
            for r in range(8):
                for j in range(len(trees)):
                    i=((j if r%2 else -j)+r)%len(trees)
                    out=d/f'edited-{i}.so'
                    cmd=[trees[i]/'.lake/build/bin/patchelf','--shrink-rpath','--output',out,target]
                    start=time.perf_counter_ns()
                    run(cmd)
                    if r: times[i].append(time.perf_counter_ns()-start)
            raw=(d/'edited-0.so').read_bytes()
            for i,tree in enumerate(trees):
                out=d/f'edited-{i}.so'
                assert raw==out.read_bytes()
                assert run([tree/'.lake/build/bin/patchelf','--print-rpath',out])==os.fsencode(d)+b'\n'
                assert run([sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).test())',out])==b'37\n'
            records[kind].update(process_ns=times, median_process_ms=[round(median(q)/1e6,3) for q in times], identical_bytes=True,returned=37)
    return records
if __name__=='__main__':
    print(json.dumps(measurements([Path(p).resolve() for p in sys.argv[1:]]),indent=2))
