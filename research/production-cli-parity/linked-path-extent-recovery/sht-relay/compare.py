from pathlib import Path
import json,hashlib,importlib.util,struct
import sys
w=Path(sys.argv[1]);r=json.loads((w/'report.json').read_text())
s=importlib.util.spec_from_file_location('roles',str(Path(__file__).with_name('roles.py')));m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
out={}
for label,row in r['cases'].items():
 source=row['files']['source'];orig=(w/label/'source').read_bytes();obs=m.observe(orig);vs=source['versions'];j={}
 for name in ['growth','growth.set','growth.removed','relay','relay.set','relay.repeat','relay.removed']:
  f=row['files'][name];bs=(w/label/name).read_bytes();view=m.observe(bs)
  j[name]={'sha':f['sha'],'size':len(bs),'changedOriginalBytes':[i for i in range(len(orig)) if bs[i]!=orig[i]],'versionsBothExact':f['versions']==vs,'runtimeSymbolNamesExact':view['program'][0]['symNames']==obs['program'][0]['symNames'],'runtimePoolSize':view['program'][0]['strsz'],'opaquePayloadExact':f['payload']==source['payload'],'oldSHTExact':f['oldShTablePreserved'],'nativeExit':f['native']['exit'],'nativeVersion':f['native']['stdout'].strip(),'provider':f['native']['privateProvider'],'printed':f['print']['stdout'].strip()}
  assert f['native']['stdout'].strip()==('apt 9.7.6 (arm64)' if name.endswith('.set') or name.endswith('.repeat') else 'apt 2.8.4 (arm64)')
  assert j[name]['versionsBothExact'] and j[name]['runtimeSymbolNamesExact'] and j[name]['runtimePoolSize']==1703 and j[name]['nativeExit']==0
 assert j['relay.set']['oldSHTExact'] and j['relay.removed']['oldSHTExact']
 if label=='covered':assert not j['growth.set']['opaquePayloadExact'] and j['relay.set']['opaquePayloadExact']
 if label=='shoff':assert j['growth.set']['opaquePayloadExact'] and not j['relay.set']['opaquePayloadExact']
 assert (w/label/'relay.set').read_bytes()==(w/label/'relay.repeat').read_bytes()
 out[label]=j
(w/'comparison.json').write_text(json.dumps(out,indent=2)+'\n')
for label,j in out.items():print(label,[(n,x['opaquePayloadExact'],x['oldSHTExact'],len(x['changedOriginalBytes']),x['size']) for n,x in j.items() if n.endswith('.set')])
