import pathlib,struct,subprocess,json,hashlib,ctypes,argparse,re
A=argparse.ArgumentParser();A.add_argument('--expect-repair',action='store_true');A.add_argument('--cc',required=True);A.add_argument('--binary',required=True);A.add_argument('--label',required=True);a=A.parse_args()
p=pathlib.Path(__file__).resolve().parent;o=p/a.label;o.mkdir()
old='/nix/store/'+'0'*32+'-obsolete-only/lib'
hashf=lambda f:hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()
def shape(b):
 u=lambda fmt,off:struct.unpack_from('<'+fmt,b,off)
 sh=u('Q',40)[0];ss=[u('IIQQQQIIQQ',sh+i*64) for i in range(u('H',60)[0])];st=ss[u('H',62)[0]]
 text=lambda off:b[off:b.index(0,off)].decode('utf8',errors='backslashreplace')
 ns=[text(st[4]+s[0]) for s in ss];ds=ss[ns.index('.dynstr')];vd=ss[ns.index('.gnu.version_d')];dy=ss[ns.index('.dynamic')]
 refs=[];pos=0;nodes=[]
 for j in range(vd[7]):
  ver,flags,ndx,cnt,ha,aux,nxt=u('HHHHIII',vd[4]+pos);aa=pos+aux
  for k in range(cnt):
   nn,an=u('II',vd[4]+aa);refs.append({'node':j,'aux':k,'name':text(ds[4]+nn),'name_offset':nn,'field':vd[4]+aa});aa+=an
  nodes.append(vd[4]+pos);pos+=nxt
 rows=[(dy[4]+i*16,*u('QQ',dy[4]+i*16)) for i in range(dy[5]//16)]
 paths=[text(ds[4]+v) for off,t,v in rows if t in (15,29)]
 return {'refs':refs,'nodes':nodes,'dynamic':rows,'pool':ds,'paths':paths,'vd':vd,'shoff':sh,'vd_index':ns.index('.gnu.version_d')}
base=o/'base.so';cmd=[a.cc,'-shared','-fPIC',str(p/'fixture.c'),'-Wl,--version-script='+str(p/'versions.map'),'-Wl,-rpath,'+old,'-o',str(base)];subprocess.run(cmd,check=True);compile_cmd=cmd
b=base.read_bytes();s=shape(b);pathoff=next(v for off,t,v in s['dynamic'] if t==29)
variants={'normal-parent':b}
for name,offset,val,fmt in [('version-alias',s['refs'][1]['field'],pathoff,'I'),('version-suffix-alias',s['refs'][1]['field'],pathoff+len(old)-3,'I'),('runtime-primary-mismatch',next(off+8 for off,t,v in s['dynamic'] if t==0x6ffffffc),s['vd'][3]+1,'Q'),('runtime-count-mismatch',next(off+8 for off,t,v in s['dynamic'] if t==0x6ffffffd),1,'Q'),('malformed-aux',s['nodes'][0]+12,0xfffffff0,'I'),('malformed-next',s['nodes'][0]+16,0xfffffff0,'I')]:
 c=bytearray(b);struct.pack_into('<'+fmt,c,offset,val);variants[name]=bytes(c)
null=next(off for off,t,v in s['dynamic'] if t==0);c=bytearray(b);struct.pack_into('<QQ',c,null+16,0x6abc9999,0);variants['unknown-after-null']=bytes(c)
results=[]
for name,bb in variants.items():
 source=o/(name+'.so');source.write_bytes(bb);sh=hashf(source)
 try:before=shape(bb)['refs']
 except Exception:before=None
 for label,args in [('short',['--set-rpath','/other']),('long',['--set-rpath','/relocated/'+'L'*100]),('shrink',['--shrink-rpath']),('remove',['--remove-rpath'])]:
  target=o/(name+'-'+label+'.so');cmd=[a.binary,*args,'--output',str(target),str(source)];rr=subprocess.run(cmd,capture_output=True,text=True)
  rec={'source':name,'operation':label,'source_sha256':sh,'argv':cmd,'exit':rr.returncode,'stderr':rr.stderr,'input_unchanged':sh==hashf(source),'source_versions':before}
  if rr.returncode==0:
   data=target.read_bytes();rec.update(sha256=hashf(target),old_literal=old.encode() in data,old_nix_hash=(b'0'*32 in data))
   try:
    after=shape(data);rec['target_versions']=after['refs'];rec['paths']=after['paths'];rec['same_version_texts']=before is not None and [x['name'] for x in before]==[x['name'] for x in after['refs']]
   except Exception as ex:rec['target_version_parse_error']=str(ex)
   if name=='normal-parent':
    try:rec['exported']=ctypes.CDLL(str(target)).exported()
    except Exception as ex:rec['load_error']=str(ex)
   rd=subprocess.run(['readelf','-dW',str(target)],capture_output=True,text=True,check=True)
   paths=re.findall(r'\((?:RUNPATH|RPATH)\).*?\[(.*?)\]',rd.stdout)
   expected={'short':['/other'],'long':['/relocated/'+'L'*100],'shrink':[''],'remove':[]}[label]
   rec['readelf_paths']=paths
   assert paths==expected,(name,label,paths)
  assert rec['input_unchanged']
  if a.expect_repair:
   assert rr.returncode==0,(name,label,rr.stderr)
   if name=='normal-parent':
    assert rec['old_nix_hash']==(label=='remove') and rec['same_version_texts'] and rec['exported']==42
   elif name not in ('malformed-aux','malformed-next'):
    assert rec['old_nix_hash'] and rec['same_version_texts']
   else: assert rec['old_nix_hash']
  results.append(rec)
report={'binary':a.binary,'binary_sha256':hashf(a.binary),'compile':compile_cmd,'results':results}
(o/'results.json').write_text(json.dumps(report,indent=2)+'\n')
for r in results:print(r['source'],r['operation'],r['exit'],'old='+str(r.get('old_nix_hash')),'versions='+str(r.get('same_version_texts')),'exported='+str(r.get('exported')))
