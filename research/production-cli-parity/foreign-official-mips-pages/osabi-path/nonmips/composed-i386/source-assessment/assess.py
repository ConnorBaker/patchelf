from pathlib import Path
import subprocess,struct,math,json,hashlib,gzip,tempfile,os
import argparse
ap=argparse.ArgumentParser();ap.add_argument('--repo',required=True);ap.add_argument('--out');args=ap.parse_args();repo=args.repo;base='255e6f00046886ba4bfa27214ef9d5abb0223d87';root='research/production-cli-parity/foreign-official-mips-pages';proof=root+'/residual-consumers/backing-insertion/source-geometry/field-image';get=lambda ref,p:subprocess.check_output(['git','-C',repo,'show',ref+':'+p]);H=lambda b:hashlib.sha256(b).hexdigest()
b=get('2b4b49d3','tests/no-rpath-prebuild/no-rpath-i386');ph,sh=struct.unpack_from('<II',b,28);ps,pn,ss,sn,names=struct.unpack_from('<5H',b,42);P=[struct.unpack_from('<8I',b,ph+i*ps)for i in range(pn)];S=[struct.unpack_from('<10I',b,sh+i*ss)for i in range(sn)];di=next(i for i,s in enumerate(S)if s[1]==6);dyn=S[di];pool=S[dyn[6]];li=next(i for i,p in enumerate(P)if p[0]==1 and p[2]<=pool[3]and pool[3]+pool[5]<=p[2]+p[4]);owner=P[li];rows=[]
for at in range(dyn[4],dyn[4]+dyn[5],8):
 k,v=struct.unpack_from('<II',b,at)
 if k==0:break
 rows.append((k,v))
text=b'$ORIGIN/libs';cut=owner[1]+owner[4];extra=pool[5]+len(text)+1;alignment=4096
for p in P:
 if p[1]>=cut:alignment=math.lcm(alignment,max(1,p[7]))
for s in S:
 if s[4]>=cut:alignment=math.lcm(alignment,max(1,s[8]))
advance=(extra+alignment-1)//alignment*alignment;records=[]
for s in S:
 if s[1]==9:
  entries=[struct.unpack_from('<II',b,at)for at in range(s[4],s[4]+s[5],8)];records.append(dict(file=s[4],size=s[5],entries=entries,relativeSites=[va for va,info in entries if info%256==8]))
assert b[4]==1 and struct.unpack_from('<H',b,18)[0]==3;assert not any(k in[15,29]for k,v in rows);assert cut==1336 and extra==87 and alignment==4096 and advance==4096 and b[cut]!=0
assert P[3][1]==cut;assert all(not x['relativeSites']for x in records)
writer=get('39196b7d','lean/Patchelf/Elf/ClassPlacement.lean').decode();assert 'let advance := Layout.roundUp area.len alignment' in writer
older=get(base,'research/production-cli-parity/path-insertion/source-stage/StagedQualification.lean').decode();assert 'src[4]? = some 2' in older
layout=get(base,proof+'/source-layout/SourceLayout.lean').decode();assert 'machine : o.f.field b o.f.header 0 .machine=8' in layout and '"source string row"=.ok o.pathRow' in layout
results=json.loads(get(base,root+'/osabi-path/nonmips/composed-i386/results.json'));actual=results['guarded']['outputs']['i386-plain'];assert actual['bytes']-len(b)==advance
out=dict(source=H(b),sourceSize=len(b),EI_CLASS=b[4],machine=3,request=text.decode(),requestBytes=len(text),poolSection=dyn[6],poolFile=[pool[4],pool[5]],poolVA=pool[3],poolLoad=li,cut=cut,virtualCut=owner[2]+owner[4],growthBytes=extra,alignmentLCM=alignment,advance=advance,formula='roundUp(87, lcm(4096, all later PH/SHT alignments)) = 4096',firstSourceBytesAtCut=list(b[cut:cut+8]),anotherLOADStartsAtCut=P[3][1]==cut,zeroRoom=False,activeDynamicCount=len(rows),availableNullRows=dyn[5]//8-len(rows),dynamicFile=[dyn[4],dyn[5]],shiftedDynamicFile=[dyn[4]+advance,dyn[5]],sourceSHT=sh,shiftedSHT=sh+advance,relocationWindows=records,actualPriorRecordedOutput=actual,observedSizeAdvance=actual['bytes']-len(b),sourceOnlyReuseBlocked={'oldELF64':'EI_CLASS=1 contradicts source class=2; ZeroRoom false independently','MIPSGrowth':'machine3 contradicts machine8; no path row contradicts existing-path uniqueIndex'},sourceHashes={'ClassPlacement391':H(writer.encode()),'StagedQualification':H(older.encode()),'MIPSSourceLayout':H(layout.encode())})
print(json.dumps(out,indent=2))
if args.out:Path(args.out).write_text(json.dumps(out,indent=2)+'\n')
