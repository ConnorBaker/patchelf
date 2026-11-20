from pathlib import Path
import json,hashlib,subprocess,gzip
w=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
files=['repo/lean/Patchelf/Elf/SharedProgramSchema.lean','repo/lean/Patchelf/Elf/Encoder.lean','repo/lean/Patchelf/Elf/ByteRoundtrip.lean','SharedProgramCodec.lean','SharedSchemaLaw.lean','SharedEmittedProgram.lean','proof/SyncLayout.lean','proof/ActualEncodedPHT.lean','FormatControls.lean','ActualHeaderCountControl.lean','HeaderElectionControl.lean','AuditFinal.lean','replay-portable.py','review-bindings.py']
rows=[]
for n in files:
 p=w/n;s=p.read_text().splitlines();r=dict(path=n,sha256=sha(p),physical=len(s),nonblank=sum(bool(x.strip()) for x in s))
 if p.with_suffix('.olean').exists():r['olean_sha256']=sha(p.with_suffix('.olean'))
 rows.append(r)
sdk=Path('/tmp/patchelf-shrink-private-sdk/lean-4.29.1-linux_aarch64/bin/lean')
r={'status':'bounded shared-schema experiment, not selected production or source_common completion','source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=w/'repo',text=True).strip(),'parent':'f233c0b6','sdk':{'lean':str(sdk),'sha256':sha(sdk),'version':subprocess.check_output([str(sdk),'--version'],text=True).strip()},'files':rows,'normal_binary_sha256':sha(w/'repo/lean/.lake/build/bin/patchelf'),'compiler_binding_review':json.loads((w/'binding-review.json').read_text()),'all_owned_standard_axiom_audits':486,'finite_cli_pairs':12,'format_component_checks':108,'runtime_source_census':{'whole_tracked':[106,31704,28568],'default':[101,31549,28432],'main':[89,25937,23236],'main_delta':[1,30,27]},'scope':['universal actual shared programWrite equals legacy writer, preserving UInt word truncation','generic actual field read of same schema, both class sizes/endians, first matching label/absent default','source splice separation derives class field value of actual encodeBody row','no source-qualified own-header table election, linked pool uniqueness, full new-text public source_common, or whole ELF parity proved'],'failures_preserved':'attempts archive; first normal build failed ByteRoundtrip; five actual proof adapters required; first static census corrected umbrella/default-test mismatch; raw-body vs public assertion corrected by actual trailer restoration'}
(w/'report.json').write_text(json.dumps(r,indent=2)+'\n')
