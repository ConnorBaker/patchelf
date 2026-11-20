"""A bounded lookup-only comparison, never a default CLI policy change."""
import argparse,hashlib,json,os,shutil,struct,subprocess,sys
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ['sdk','lib','cli-lib','fixtures','separated','output']:p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();here=Path(__file__).resolve().parent;work=a.output.resolve();work.mkdir()
env=dict(os.environ,LEAN_PATH=f'{work}:{a.lib.resolve()}:{a.cli_lib.resolve()}',
         PATH=str(a.sdk.resolve()/'bin')+os.pathsep+os.environ.get('PATH',''))
lean=a.sdk.resolve()/'bin/lean'
def run(args):
 r=subprocess.run([str(x) for x in args],cwd=work,env=env,capture_output=True,text=True)
 assert r.returncode==0,(args,r.stdout,r.stderr)
 return r.stdout
modules=['CommonSysv','RoleSysv','Qualify','Compare']
for m in modules:
 shutil.copy(here/(m+'.lean'),work)
 run([lean,'-DwarningAsError=true',m+'.lean','-o',m+'.olean'])
run([a.sdk.resolve()/'bin/leanchecker',*modules])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def dynamics(b):
 ph=struct.unpack_from('<Q',b,32)[0];pn=struct.unpack_from('<H',b,56)[0]
 dp=next(struct.unpack_from('<IIQQQQQQ',b,ph+56*i) for i in range(pn) if struct.unpack_from('<I',b,ph+56*i)[0]==2)
 rows=[]
 for pos in range(dp[2],dp[2]+dp[5],16):
  tag,val=struct.unpack_from('<QQ',b,pos)
  if not tag:break
  rows.append((tag,val,pos))
 return rows
def hits(path,*names):return json.loads(run([sys.executable,here/'Native.py',path,*names]))
def linked_view(path,label):
 b=bytearray(path.read_bytes());sh=struct.unpack_from('<Q',b,40)[0];sn=struct.unpack_from('<H',b,60)[0]
 ss=[struct.unpack_from('<IIQQQQIIQQ',b,sh+64*i) for i in range(sn)]
 si,sym=next((i,s) for i,s in enumerate(ss) if s[1]==11);pool=ss[sym[6]]
 wanted={5:pool[3],6:sym[3]}
 for tag,kind in [(4,5),(0x6ffffef5,0x6ffffff6)]:
  tables=[x for x in ss if x[1]==kind and x[6]==si]
  if tables:wanted[tag]=tables[0][3]
 for tag,val,pos in dynamics(b):
  if tag in wanted:struct.pack_into('<Q',b,pos+8,wanted[tag])
 linked=work/(label+'-linked.so');linked.write_bytes(b);return linked
records=[]
for shape,old in [('whole','/long/available/original/path'),('suffix','path')]:
 for style in ['gnu','both']:
  src=a.fixtures.resolve()/(shape+'-'+style+'-split.so');dst=work/(shape+'-'+style+'.so');before=sha(src)
  qualification=run([lean,'--run','Qualify.lean',src])
  construction=run([lean,'--run','Compare.lean',src,dst])
  assert sha(src)==before
  assert hits(src,old)[old]==42
  actual=hits(dst,old,'changed','stub');assert actual=={old:42,'changed':None,'stub':None}
  linked=linked_view(dst,shape+'-'+style)
  selected=hits(linked,old,'changed','stub');assert selected=={old:None,'changed':42,'stub':None}
  bt=[x[0] for x in dynamics(src.read_bytes())];at=[x[0] for x in dynamics(dst.read_bytes())]
  assert 0x6ffffef5 in bt and 0x6ffffef5 not in at and 4 in at
  alternative=a.separated.resolve()/(shape+'-'+style+'-separated.so')
  alt=hits(alternative,old,'changed','stub');assert alt==actual
  altlinked=linked_view(alternative,shape+'-'+style+'-separated')
  altsel=hits(altlinked,old,'changed','stub');assert altsel==selected
  assert 0x6ffffef5 in [x[0] for x in dynamics(alternative.read_bytes())]
  assert alternative.stat().st_size==dst.stat().st_size
  records.append(dict(case=shape+'-'+style,source=before,emitted=sha(dst),selected_view=sha(linked),source_size=src.stat().st_size,target_size=dst.stat().st_size,
   qualification=qualification,construction=construction,runtime=actual,selected=selected,source_tags=bt,target_tags=at,
   two_gnu_comparison=dict(sha256=sha(alternative),bytes=alternative.stat().st_size,runtime=alt,selected=altsel,gnu_tag_present=True)))
(work/'results.json').write_text(json.dumps(records,indent=2)+'\n')
print('4 original-only qualifiers; 4 constructed ELF outputs; 20 native source/SysV/two-GNU export checks passed')
