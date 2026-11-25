"""Check a previously successful fallback on a shared library, including its in-process program table."""
from pathlib import Path
import runpy
import shutil
import struct

HERE = Path(__file__).resolve().parent
p = runpy.run_path(str(HERE/'package.py'))
run, observe, sha = p['run'],p['observe'],p['sha']


def compare(work, bins, no_sort=False):
    install = work/'install'
    lib = install/'lib'
    lib.mkdir(parents=True)
    (work/'provider.c').write_text('int provider(void){return 73;}')
    (work/'library.c').write_text('extern int provider(void);static volatile int anchor=19;'
        'int call(void){return provider();}void *where(void){return(void *)&anchor;}')
    run(['cc','-shared','-nostdlib','-fPIC','-Wl,-soname,libphysical.so','provider.c','-o',lib/'libphysical.so'],work)
    observer = work/'read-library'
    run(['cc',HERE/'dso-reader.c','-ldl','-o',observer],work)
    src = install/'original.so'
    def check(file, physical, va):
        idx, addr, pa, value = map(int,run([observer,file],work).stdout.split())
        metadata = observe(file)
        assert (idx,addr,pa,value) == (metadata['row'],metadata['va'],metadata['pa'],73)
        return dict(reads=metadata,raw=pa==physical,delta=(pa-addr)%2**64==(physical-va)%2**64,
                    provider=value,file=sha(file))
    results = {}
    for protect in ('relro','norelro'):
        run(['cc','-nostdlib','-fPIC','-shared','-fuse-ld=bfd',
             '-Wl,-z,separate-code,--spare-dynamic-tags=0','-Wl,-z,'+protect,
             '-Wl,-rpath,$ORIGIN/lib','-Wl,-Bsymbolic','library.c','-L'+str(lib),'-lphysical','-o',src],work)
        old = src.read_bytes()
        base = observe(src)
        for name,pa in [('zero',0),('affine',base['pa'])]:
            data = bytearray(old)
            off,_ = p['header'](data)[base['row']]
            struct.pack_into('<Q',data,off+24,pa)
            src.write_bytes(data)
            original = check(src,pa,base['va'])
            assert original['raw'] and original['delta']
            item = dict(original=original)
            for role, tool in bins.items():
                stage = work/'stage'
                shutil.copytree(install,stage)
                dst = stage/'target.so'
                order = ['--no-sort'] if no_sort else []
                run([tool,*order,'--no-default-lib','--output',dst,src],work)
                moved = work/'relocated'
                stage.rename(moved)
                dst = moved/dst.name
                lines = run(['readelf','-Wd',dst],work).stdout.splitlines()
                assert any('(FLAGS_1)' in line and 'NODEFLIB' in line for line in lines)
                item[role] = check(dst,pa,base['va'])
                (moved/'lib/libphysical.so').unlink()
                absent = run([observer,dst],work,check=False)
                assert absent.returncode == 3 and 'libphysical.so' in absent.stderr
                shutil.rmtree(moved)
            results[protect+'-'+name] = item
    choose = results['relro-zero']
    assert choose['selected']['raw'] and choose['selected']['delta']
    assert choose['candidate']['raw'] and not choose['candidate']['delta']
    assert all(results['norelro-'+name]['selected'] == results['norelro-'+name]['candidate'] for name in ('zero','affine'))
    return results
