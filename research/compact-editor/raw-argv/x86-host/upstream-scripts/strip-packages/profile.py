import os,re,subprocess,sys,shutil,struct,gzip,json
from pathlib import Path
d=Path(__file__).resolve().parent
q=Path('/nix/store/0pdc1hrqm1hiyw25cxjas2mx10sinry8-qemu-for-vm-tests-11.1.2/bin/qemu-x86_64')
assert q.is_file()
tools=d/'cross/usr/bin'
def bin(n):return tools/('x86_64-linux-gnu-'+n)
def cmd(args,env=None):
 p=subprocess.run(args,env=env,capture_output=True);return (p.returncode,p.stdout.decode(errors='replace'),p.stderr.decode(errors='replace'))
def be(args):
 result=cmd([bin(args[0]),*args[1:]],{**os.environ,'LD_LIBRARY_PATH':str(d/'cross/usr/lib/aarch64-linux-gnu')});assert result[0]==0,(args[0],result);return result
def profile(p):
 s=p.read_bytes();h=struct.unpack_from('<16sHHIQQQIHHHHHH',s);ph=[struct.unpack_from('<IIQQQQQQ',s,h[5]+i*h[9]) for i in range(h[10])]
 sh=[struct.unpack_from('<IIQQQQIIQQ',s,h[6]+i*h[11]) for i in range(h[12])];names=sh[h[13]];st=s[names[4]:names[4]+names[5]]
 sec={st[n[0]:].split(b'\0')[0].decode():[n[3],n[4],n[5]] for n in sh}
 return {'size':len(s),'gzip9':len(gzip.compress(s,9,mtime=0)),'phoff':h[5],'loads':[[x[2],x[3],x[5],x[6],x[7]] for x in ph if x[0]==1],'dynstr':sec.get('.dynstr'),'dynamic':sec.get('.dynamic'),'shoff':h[6]}
def call(p):
 return cmd([q,'-L',d/'guest',p])
def measure(ed,source,page):
 base=d/'result'/f'{ed}-{source}-{page}';bundle=base/'build';base.mkdir(parents=True,exist_ok=True);bundle.mkdir();lib=bundle/'lib';lib.mkdir()
 for n in ('libfoo.so','libbar.so'):shutil.copyfile(d/'orig'/n,lib/n)
 assert cmd([d/'upstream','--set-rpath','$ORIGIN',lib/'libfoo.so'])[0]==0
 src=d/'orig'/source;private=bundle/'p';p=d/ed;init='$ORIGIN/lib:'+'q'*788; assert len(init)==800;fin='$ORIGIN/lib:'+'r'*((16000 if page==65536 else 1600)-12)
 args=[] if not page else ['--page-size',str(page)]
 res=cmd([p,*args,'--set-rpath',init,'--output',private,src]);assert res== (0,'',''),res;private.chmod(0o755)
 v={'original':profile(src),'first':profile(private),'first_call':call(private)}
 before=bundle/'first';shutil.copy2(private,before)
 be(['objcopy','--only-keep-debug',private,bundle/'p.debug'])
 be(['strip','--strip-all',private]);v['stripped']=profile(private);v['stripped_call']=call(private)
 be(['objcopy','--add-gnu-debuglink='+str(bundle/'p.debug'),private,bundle/'linked']);(bundle/'linked').chmod(0o755)
 v['debuglink']=profile(bundle/'linked');v['linked_call']=call(bundle/'linked');v['debug_file_bytes']=(bundle/'p.debug').stat().st_size
 addr=next(l.split()[0] for l in be(['nm','-n',bundle/'p.debug'])[1].splitlines() if l.endswith(' T main'))
 v['line_from_debug']=be(['addr2line','-e',bundle/'p.debug',addr])[1];v['line_from_linked']=be(['addr2line','-e',bundle/'linked',addr])[1]
 final=bundle/'edited';rc=cmd([p,'--set-rpath',fin,'--output',final,bundle/'linked']);v['second_status']=rc
 if rc[0]==0:
  final.chmod(0o755);v['final']=profile(final);assert cmd([p,'--print-rpath',final])[1]==fin+'\n'
  v['line_after_edit']=be(['addr2line','-e',final,addr])[1]
  moved=base/'moved';bundle.rename(moved);v['moved_call']=call(moved/'edited');(moved/'lib/libbar.so').rename(moved/'lib/away');v['withdrawn']=call(moved/'edited')
 return v
if __name__=='__main__':
 for ed in sys.argv[1:]:
  data={}
  for source,page in [('main-no-pie',0),('main-no-pie-rpath',8192),('main-no-pie-rpath',65536)]:
   key=source+'-'+str(page);v=measure(ed,source,page);data[key]=v
   print(ed,key,[(k,v[k]['size'],v[k]['gzip9']) for k in ('original','first','stripped','debuglink','final') if k in v],v['first_call'][0],v['stripped_call'][0],v['line_from_linked'].strip(),v.get('line_after_edit','').strip(), v.get('moved_call',[0])[0],v.get('withdrawn',[0])[0],flush=True)
  (d/(ed+'.json')).write_text(json.dumps(data,indent=2))
