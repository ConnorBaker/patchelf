from pathlib import Path
import sys
name=sys.argv[1]
p=Path('Bucket.lean' if name=='bucketSolve' else 'Fast.lean')
body=p.read_text().split('def '+name+' (')[1].split('\ntheorem ')[0]
print('import Patchelf.CLI.Flags\nnamespace Patchelf.CLI.NeededIndex\nopen Patchelf.Elf ClassView StoredNeeded\ndef copy ('+body)
print('theorem bound : copy src f ds holds = solve src f ds holds := rfl\nend Patchelf.CLI.NeededIndex')
