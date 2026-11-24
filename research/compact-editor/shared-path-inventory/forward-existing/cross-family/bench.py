from pathlib import Path
import json,random,subprocess as sp,os,statistics,time,sys
def main(w,modes):
  cpu=min(os.sched_getaffinity(0));os.sched_setaffinity(0,{cpu})
  png='/nix/store/6prhznz9mhn4021ag2wmx9vn8ssckin5-libpng-apng-1.6.59/lib/libpng16.so.16'
  inputs=[('soname',png,['--set-soname','libpng-renamed-for-package.so']),('needed',png,['--replace-needed','libz.so.1','libnew-zlib-for-package.so.1']),('path',str(w/'nix/grown.so'),['--set-rpath','/unused'])]
  results={'cpu':cpu,'modes':modes,'rounds':19,'cases':{}}
  for lab,src,args in inputs:
    rows={mode:[] for mode in modes};results['cases'][lab]={'file':src if src.startswith('/nix/store') else 'nix/grown.so','args':args,'samples':rows}
    rng=random.Random(726)
    for epoch in range(21):
      run=list(modes);rng.shuffle(run)
      for mode in run:
        t=time.monotonic_ns()
        p=sp.Popen([w/mode,*args,'--output',w/'benchmark-output.so',src],stdout=sp.DEVNULL,stderr=sp.DEVNULL)
        _,rc,used=os.wait4(p.pid,0);p.returncode=os.waitstatus_to_exitcode(rc)
        elapsed=time.monotonic_ns()-t;assert p.returncode==0,(lab,mode,p.returncode)
        if epoch>=2:rows[mode].append([round(elapsed/1e6,4),round((used.ru_utime+used.ru_stime)*1e3,4),used.ru_maxrss])
    print(lab,{k:[round(statistics.median(row[j] for row in rr),2) for j in range(3)] for k,rr in rows.items()},flush=True)
  (w/'timing.json').write_text(json.dumps(results,separators=(',',':'))+'\n')
if __name__=='__main__':main(Path.cwd(),sys.argv[1:])
