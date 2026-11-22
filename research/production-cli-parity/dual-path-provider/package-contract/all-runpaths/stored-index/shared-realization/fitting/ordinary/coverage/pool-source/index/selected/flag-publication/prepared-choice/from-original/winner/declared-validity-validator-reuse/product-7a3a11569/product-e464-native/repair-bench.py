from pathlib import Path
import subprocess as sp,hashlib,json,os,time,resource,random,statistics,argparse
ap=argparse.ArgumentParser();ap.add_argument('--native',type=Path,required=True);ap.add_argument('--selected',type=Path,required=True);ap.add_argument('--inputs',type=Path,required=True);ap.add_argument('--work',type=Path,required=True);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--cpu',type=int,default=17);args=ap.parse_args();os.sched_setaffinity(0,{args.cpu});sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
bins={'selected':args.selected.resolve(),'candidate':args.native.resolve()}
cases=['tail-equal','tail-different','pointer-different'];inputs=args.inputs.resolve();results={k:[]for k in cases};w=args.work.resolve();w.mkdir(exist_ok=True)
def run(case,engine,round):
 src=inputs/(case+'.so');before=sha(src);dest=w/(engine+'-'+case+'.out');dest.write_bytes(b'existing destination');dest.chmod(0o640);os.utime(dest,ns=(1700000000000000000,1700000000000000000));pre=dest.stat();usage=resource.getrusage(resource.RUSAGE_CHILDREN);start=time.perf_counter_ns();args=['--set-rpath','$ORIGIN/new','--output',str(dest),str(src)];p=sp.run([bins[engine],*args],capture_output=True,timeout=60);elapsed=time.perf_counter_ns()-start;end=resource.getrusage(resource.RUSAGE_CHILDREN);post=dest.stat();out={'round':round,'engine':engine,'argv':args,'rc':p.returncode,'stdout':p.stdout.decode(),'stderr':p.stderr.decode().replace(str(dest),'DEST'),'outputSHA':sha(dest),'bytes':post.st_size,'mode':post.st_mode&0o777,'wallNs':elapsed,'childCPUSeconds':end.ru_utime+end.ru_stime-usage.ru_utime-usage.ru_stime,'inputSHA':before};assert sha(src)==before
 if p.returncode:assert dest.read_bytes()==b'existing destination'and(pre.st_mode,pre.st_mtime_ns,pre.st_ino)==(post.st_mode,post.st_mtime_ns,post.st_ino)
 else:
  a=sp.run([bins[engine],'--print-rpath',dest],capture_output=True,check=True);out['print']=a.stdout.decode();assert out['print']=='$ORIGIN/new\n'
 return out
for case in cases:
 for engine in bins:run(case,engine,-1)
for n in range(8):
 order=list(cases);random.Random(n).shuffle(order)
 for case in order:
  pair={}
  for engine in (['selected','candidate']if n%2==0 else ['candidate','selected']):pair[engine]=run(case,engine,n)
  keys=['rc','stdout','stderr','outputSHA','bytes','mode','inputSHA','print']
  assert all(pair['selected'].get(k)==pair['candidate'].get(k)for k in keys),(case,pair)
  assert pair['candidate']['rc']==(1 if case=='pointer-different'else 0),(case,pair)
  results[case].append(pair)
summary={}
for case,rs in results.items():
 ratios=[v['candidate']['wallNs']/v['selected']['wallNs']for v in rs]
 summary[case]={'selectedMedianWallMs':statistics.median(v['selected']['wallNs']for v in rs)/1e6,'candidateMedianWallMs':statistics.median(v['candidate']['wallNs']for v in rs)/1e6,'pairedRatioMedian':statistics.median(ratios),'pairedRatioRange':[min(ratios),max(ratios)],'selectedMedianChildCPUms':statistics.median(v['selected']['childCPUSeconds']for v in rs)*1000,'candidateMedianChildCPUms':statistics.median(v['candidate']['childCPUSeconds']for v in rs)*1000}
args.report.write_text(json.dumps({'binaries':{k:sha(v)for k,v in bins.items()},'affinity':[args.cpu],'pairsPerCase':8,'warmupPerBinaryPerCase':1,'commands':54,'cases':results,'summary':summary},indent=2)+'\n');print(json.dumps(summary,indent=2))
