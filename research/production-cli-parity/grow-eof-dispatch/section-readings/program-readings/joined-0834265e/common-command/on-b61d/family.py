from pathlib import Path
import sys,json,gzip,subprocess as sp,os,hashlib
d=Path(sys.argv[1]);load=lambda x:json.loads(gzip.decompress(x));git=lambda *args:sp.check_output(['git',*args]);p=(d/'fam-path').read_text().strip();o='626fd3c48:'+p;c='ec4e346b5:'+p+'/on-ad5f/crossed-abi'
width=load(git('show',o+'/on-ad5f/bindings.json.gz'));cross=load(git('show',c+'/bindings.json.gz'));r=load(git('show',o+'/routes.json.gz'))|load(git('show',o+'/on-ad5f/routes-delta.json.gz')); prior=json.load(gzip.open(d/'prior.gz'));product=json.load(gzip.open(d/'357.gz'))
print('overlap',len(width),len(cross),set(width)-set(cross),set(cross)-set(width))
for k in width.keys()&cross.keys():
 if width[k]['source']!=cross[k]['source']:print('diff',k)
for k,row in (width|cross).items():
 if k in product:continue
 if k in prior and prior[k]['source']!=row['source']:print('source conflict to core',k);continue
 f=d/'source'/(k+'.lean')
 if k in {'CrossedCases','CrossedSource','CrossedCommand'}:b=git('show',c+'/'+k+'.lean')
 elif 'local' in r[k]:b=git('show',o+'/'+r[k]['local'])
 elif 'embedded' in r[k]:b=r[k]['embedded'].encode()
 else:b=git('cat-file','blob',r[k]['blob'])
 f.write_bytes(b)
 if k in r and 'patch' in r[k]:sp.run(['patch','--silent',f],input=r[k]['patch'].encode(),check=True)
 if k=='PublicSites':sp.run(['patch','--silent',f],input=git('show',c+'/PublicSites.patch'),check=True)
 assert hashlib.sha256(f.read_bytes()).hexdigest()==row['source'],k
print('missing', sorted((prior.keys()-product.keys())-{f.stem for f in (d/'source').glob('*.lean')}))
(d/'width.gz').write_bytes(gzip.compress(json.dumps(width,sort_keys=True).encode(),mtime=0));(d/'cross.gz').write_bytes(gzip.compress(json.dumps(cross,sort_keys=True).encode(),mtime=0))
