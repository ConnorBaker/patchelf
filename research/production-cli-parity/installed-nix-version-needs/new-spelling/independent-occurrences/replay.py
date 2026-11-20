import gzip,hashlib,importlib.util,json,os,struct,subprocess,sys
from pathlib import Path
here=Path(sys.argv[7]).resolve();here.mkdir()
repo,editor,upstream,scanner,independent,reader=map(Path,sys.argv[1:7])
package=repo/'research/production-cli-parity/installed-nix-version-needs'
suite=json.loads(gzip.decompress((package/'requests.json.gz').read_bytes()))
spec=importlib.util.spec_from_file_location('client',package/'new-spelling/client.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
h=lambda b:hashlib.sha256(b).hexdigest()
def run(argv,**kw):
 p=subprocess.run(list(map(str,argv)),capture_output=True,timeout=180,**kw)
 return dict(argv=list(map(str,argv)),exit=p.returncode,stdout=p.stdout.decode(errors='replace'),stderr=p.stderr.decode(errors='replace'))
def fields(b):
 sh=struct.unpack_from('<Q',b,40)[0];z,n,s=struct.unpack_from('<HHH',b,58);rows=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*z)for i in range(n)];names=rows[s]
 return [(b[names[4]+r[0]:b.index(0,names[4]+r[0])].decode(),r,i)for i,r in enumerate(rows)]
def obs(file,ref):
 b=file.read_bytes(); q=run([scanner,file,ref]);assert q['exit']==0
 needle=ref.split('-')[0].encode();positions=[];start=0
 while (at:=b.find(needle,start))>=0:positions.append(at);start=at+1
 return dict(sha256=h(b),size=len(b),hash_count=len(positions),hash_offsets=positions,nix=q['stdout'].splitlines(),scanner=q)
report={'editor':{'path':str(editor),'sha256':h(editor.read_bytes())},'upstream':{'path':str(upstream),'sha256':h(upstream.read_bytes())},'scanner_sha256':h(scanner.read_bytes()),'cases':[]}
meta=suite['sources']['cli'];source=Path(meta['path']);original=source.read_bytes();assert h(original)==meta['sha256'];provider=Path(meta['provider']);old=meta['declared']['path'];ref=provider.parent.parent.name;key=ref.split('-')[0].encode();origin='$ORIGIN/providers';fit=':'.join(origin if x==str(provider.parent)else x for x in old.split(':'));grow=fit.replace(origin,origin+'/'*(len(old)+1-len(fit)));trailer=b'INERT-NIX-REFERENCE-BEGIN\n'+key+b'\nINERT-NIX-REFERENCE-END\n'
for variant,srcbytes in [('installed',original),('trailer',original+trailer)]:
 src=here/(variant+'.elf');src.write_bytes(srcbytes);src.chmod(0o755)
 for label,text in [('fitting',fit),('growing',grow)]:
  for name,exe in [('candidate',editor),('upstream',upstream)]:
   folder=here/(variant+'-'+label+'-'+name);folder.mkdir();(folder/'providers').mkdir();(folder/'providers'/provider.name).symlink_to(provider);out=folder/'nix';q=run([exe,'--set-rpath',text,'--output',out,src]);row=dict(kind='installed-cli',variant=variant,request=label,text=text,editor=name,source=obs(src,ref),command=q)
   if q['exit']==0:
    out.chmod(0o755);row['target']=obs(out,ref);row['target']['trailer_exact_suffix']=out.read_bytes().endswith(trailer);row['target']['full_trailer_offset']=out.read_bytes().find(trailer);row['target']['trailer_bytes_after']=len(out.read_bytes())-out.read_bytes().find(trailer)-len(trailer) if trailer in out.read_bytes() else None;row['print']=run([exe,'--print-rpath',out]);row['native']=mod.native(out,'cli',provider,source);assert row['print']['stdout'].rstrip('\n')==text
   report['cases'].append(row);print(variant,label,name,q['exit'],row.get('target',{}).get('hash_count'),flush=True)
 report['source_unchanged_'+variant]=src.read_bytes()==srcbytes
# Re-elect the already present independent .rodata bytes as a correctly owned exported object.
b=bytearray(independent.read_bytes());rs=fields(b);ro=next((r,i)for name,r,i in rs if name=='.rodata');sy=next(r for name,r,i in rs if name=='.dynsym');pool=next(r for name,r,i in rs if name=='.dynstr');idx=struct.unpack_from('<I',b,sy[4]+24)[0];assert b[pool[4]+idx:b.index(0,pool[4]+idx)]==b'stub';assert ro[0][5]==33
key=bytes(b[ro[0][4]:ro[0][4]+32]);assert len(key)==32
old=run([editor,'--print-rpath',independent])['stdout'].strip();assert key.decode()in old
ref=old.removeprefix('/nix/store/').split('/')[0]
at=sy[4]+24;b[at+4]=0x11;struct.pack_into('<HQQ',b,at+6,ro[1],ro[0][3],32);obj=here/'independent-object.so';obj.write_bytes(b);before=run([reader,obj,32]);assert before['exit']==0 and before['stdout'].strip()==key.hex();report['object_source']={'parent_sha256':h(independent.read_bytes()),'sha256':h(b),'symbol_index':1,'file':ro[0][4],'address':ro[0][3],'owner':ro[1],'size':32,'read':before}
for label,text in [('fitting','$ORIGIN/new'),('growing','$ORIGIN/new'+'/'*(len(old)+1-len('$ORIGIN/new')))]:
 for name,exe in [('candidate',editor),('upstream',upstream)]:
  out=here/('object-'+label+'-'+name+'.so');q=run([exe,'--set-rpath',text,'--output',out,obj]);row=dict(kind='independent-object',request=label,text=text,editor=name,source=obs(obj,ref),command=q)
  if q['exit']==0:
   row['target']=obs(out,ref);row['read']=run([reader,out,32]);row['object_equal']=row['read']['stdout']==before['stdout'] and row['read']['exit']==0;row['print']=run([exe,'--print-rpath',out]);assert row['print']['stdout'].rstrip('\n')==text
  report['cases'].append(row);print('object',label,name,q['exit'],row.get('target',{}).get('hash_count'),row.get('object_equal'),flush=True)
(here/'report.json').write_text(json.dumps(report,indent=2)+'\n')
