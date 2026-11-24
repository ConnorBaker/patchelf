"""Link a conventional package with both optional tags absent, then move it."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,os,sys,subprocess as sp,struct,hashlib,json

a=argparse.ArgumentParser()
for key in ['repo','result','selected','resident','fresh']:a.add_argument(key,type=Path)
args=a.parse_args()
sys.path.insert(0,str(args.repo/'editor/tests'))
from comparison import upstream
sys.path.insert(0,str(args.repo/'research/compact-editor/shared-path-inventory/no-clobber/whole-table'))
from package import section

def run(*argv,ok=True,library=None,cwd=None):
    env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG']}
    if library:env['LD_LIBRARY_PATH']=str(library)
    return sp.run(argv,capture_output=True,text=True,check=ok,env=env,cwd=cwd)
def windows(src,out):
    a,b=src.read_bytes(),out.read_bytes(); sec,d=section(a,6)
    return [a[s[4]:s[4]+s[5]]==b[s[4]:s[4]+s[5]] for s in (d,sec[d[6]])]
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
with TemporaryDirectory(prefix='patchelf-first-package-') as tmp:
    w=Path(tmp); original=w/'original';original.mkdir()
    source=original/'libproduct.so';so='librelocated-product.so.7';path='$ORIGIN/relocated-providers'
    provider='libfirst-helper.so';other='libnext-helper.so'
    (w/'client.c').write_text('extern int product(void);\n#include <stdio.h>\nint main(void){printf("%d\\n",product());}\n')
    (w/'product.c').write_text('extern int package_value(void); int product(void){return package_value();}\n')
    (w/'dynamic.c').write_text('''#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdio.h>
#include <stdint.h>
static void mode(uintptr_t address){
 FILE *f=fopen("/proc/self/maps","r");char row[512],perm[8];unsigned long lo,hi;
 while(fgets(row,sizeof row,f))if(sscanf(row,"%lx-%lx %7s",&lo,&hi,perm)==3 && lo<=address && address<hi){printf(" %s",perm);break;}
 fclose(f);}
static int phmode(struct dl_phdr_info *info,size_t size,void *opaque){
 if(info->dlpi_addr!=((struct link_map *)opaque)->l_addr)return 0;
 mode((uintptr_t)info->dlpi_phdr);return 1;}
int main(int argc,char **argv){
 void *h=dlopen(argv[1],RTLD_NOW);if(!h){puts(dlerror());return 1;}
 struct link_map *m;if(dlinfo(h,RTLD_DI_LINKMAP,&m))return 2;
 for(ElfW(Dyn)*d=m->l_ld;d->d_tag;d++) if(d->d_tag==DT_STRTAB){
   printf("%s",d->d_un.d_ptr>=m->l_addr?"adjusted":"relative");mode((uintptr_t)m->l_ld);
   if(!dl_iterate_phdr(phmode,m))return 4;puts("");return 0;}return 3;}
''')
    run('cc',w/'dynamic.c','-ldl','-o',w/'dynamic')
    def helper(directory,filename,value):
        (w/'helper.c').write_text(f'int package_value(void){{return {value};}}\n')
        run('cc','-fuse-ld=bfd','-shared','-fPIC',w/'helper.c',f'-Wl,-soname,{filename}','-o',directory/filename)
    helper(original,provider,17)
    run('cc','-fuse-ld=bfd','-shared','-fPIC',w/'product.c','-L'+str(original),'-l:'+provider,'-o',source)
    def link(out,producer_dir,filename,providers):
        run('cc','-fuse-ld=bfd',w/'client.c','-L'+str(producer_dir),'-l:'+filename,'-Wl,-rpath,$ORIGIN',
            '-Wl,-rpath-link,'+str(providers),'-o',out)
    link(original/'client',original,source.name,original)
    assert run(original/'client',library=original).stdout=='17\n'
    assert run(original/'client',ok=False).returncode!=0
    old_map=run(w/'dynamic',source,library=original).stdout.strip()
    assert old_map.split()[0]=='adjusted'
    tools={'cpp':upstream(w),'selected':args.selected.resolve(),'resident':args.resident.resolve(),'fresh':args.fresh.resolve()}
    if tools['resident']==tools['selected']:del tools['resident']
    log={'original':{'hash':digest(source),'caller':17,'active':old_map},'digests':{l:digest(p) for l,p in tools.items()},'cases':{}}
    for label,tool in tools.items():
        folder=w/label if label!='cpp' else w/'cpp-out';folder.mkdir()
        suppliers=folder/'relocated-providers';suppliers.mkdir()
        helper(suppliers,provider,61);helper(suppliers,other,73)
        orig_tags=run(tool,'--print-soname','--print-rpath',source).stdout
        assert orig_tags=='\n'
        def act(name,src,argv,stage,calls,requestedSoname=None):
            out=folder/name
            for prints in [False,True]:
                dest=out if not prints else folder/(name+'.with-print')
                dest.write_bytes(b'sentinel')
                p=run(tool,'--no-clobber-old-sections',*(['--print-soname','--print-rpath','--print-needed'] if prints else []),*argv,'--output',dest,src,ok=False)
                if not prints:
                    row={'status':p.returncode,'error':p.stderr.strip()};log['cases'][label+'/'+stage]=row
                    assert not p.stdout
                else:
                    row['stdout']=p.stdout
                    assert dest.read_bytes()==out.read_bytes() and p.returncode==row['status']
                assert not p.returncode or dest.read_bytes()==b'sentinel'
            if label=='fresh' and args.selected.resolve()==args.resident.resolve():
                prev=folder/'comparison-destination';prev.write_bytes(b'sentinel')
                old=run(args.selected,'--no-clobber-old-sections',*argv,'--output',prev,src,ok=False)
                row['baseline_same_input_status']=old.returncode
                row['baseline_same_input_error']=old.stderr.strip()
                if old.returncode: assert prev.read_bytes()==b'sentinel'
            if row['status']:return None
            row['windows_on_input']=windows(src,out);row['windows_on_original']=windows(source,out)
            assert all(row['windows_on_original'])
            row['rpath']=run(tool,'--print-rpath',out).stdout.strip()
            row['soname']=run(tool,'--print-soname',out).stdout.strip()
            row['needed']=run(tool,'--print-needed',out).stdout.strip().splitlines()
            libpath=suppliers if not row['rpath'] else None
            row['active']=run(w/'dynamic',out,library=libpath).stdout.strip()
            if label=='fresh' and stage=='first-path':
                # Retain the identical emitted sections and addresses in all four comparisons.
                data=out.read_bytes()
                ph=struct.unpack_from('<Q',data,32)[0]
                n=struct.unpack_from('<H',data,56)[0]
                rows=[(ph+i*56,*struct.unpack_from('<II6Q',data,ph+i*56)) for i in range(n)]
                dy,=[r for r in rows if r[1]==2]
                load,=[r for r in rows if r[1]==1 and r[4]<=dy[4]<r[4]+r[7]]
                row['permissions']={}
                for pl in [4,6]:
                    for pd in [4,6]:
                        # A writable dynamic declaration needs writable memory for glibc's adjustments.
                        if pd==6 and pl==4:continue
                        otherfile=bytearray(data)
                        struct.pack_into('<I',otherfile,load[0]+4,pl)
                        struct.pack_into('<I',otherfile,dy[0]+4,pd)
                        witness=folder/f'perms-{pl}-{pd}.so';witness.write_bytes(otherfile)
                        row['permissions'][f'{pl}/{pd}']=run(w/'dynamic',witness).stdout.strip()
                        assert windows(source,witness)==[True,True]
            # A newly linked executable obtains DT_NEEDED from the active SONAME.
            # Preserve output name on disk, then place a link under precisely that name.
            if requestedSoname:
                alias=folder/requestedSoname;alias.unlink(missing_ok=True);alias.symlink_to(out.name)
            link(folder/'client',folder,out.name,suppliers)
            expected=requestedSoname or out.name
            assert expected in run(tool,'--print-needed',folder/'client').stdout.splitlines()
            row['client_needed']=expected
            row['call']=int(run(folder/'client',library=libpath).stdout)
            assert row['call']==calls
            provider_name=next(v for v in row['needed'] if 'helper' in v)
            wanted=suppliers/provider_name;inactive=suppliers/'hidden';wanted.rename(inactive)
            try: assert run(folder/'client',library=libpath,ok=False).returncode!=0
            finally: inactive.rename(wanted)
            return out
        rpath=['--set-rpath',path];sname=['--set-soname',so]
        first=act('path.so',source,rpath,'first-path',61)
        named=act('name.so',source,sname,'first-soname',61,so)
        both=act('combined.so',source,sname+rpath,'joined',61,so)
        act('replaced.so',source,rpath+['--replace-needed',provider,other],'joined-dependency',73)
        if first:
            act('sequential.so',first,sname,'path-then-name',61,so)
            act('reneeded.so',first,['--replace-needed',provider,other],'path-then-dependency',73)
        if named:act('seq-other.so',named,rpath,'name-then-path',61,so)
    args.result.write_text(json.dumps(log,indent=2)+'\n')
