import sys,subprocess,json
from pathlib import Path
repo=sys.argv[1];pin='95a1d27d8bd17b011a0f2e2cf03d0114085c568b';p='research/production-cli-parity/foreign-official-mips-pages/osabi-path/source-public/joint-main/'
def git(r,p):return subprocess.check_output(['git','-C',repo,'show',r+':'+p])
routes=json.loads(git(pin,p+'routes.json'))
def source(n):
 r=routes[n];return (git(pin,p+r['local']) if 'local' in r else git(r['rev'],r['path'])).decode()
s=source('LiteralArgs')
names=s[s.index('/-- The last'):s.index('def args')]
Path('ArgSyntax.lean').write_text('import Patchelf.CLI.Flags\nopen Patchelf.Elf Patchelf.CLI\nnamespace ClassLiteral\n'+names+'''def options (dest : String) (force : Bool) : Options := { outputPath := some ⟨dest⟩, forceRpath := force }
def opts (dest : String) (force debug : Bool) : Options := {options dest force with debug}
end ClassLiteral
''')
for n in ['OperandLaw','AbiCompact','AbiLiteralChars','ParsedGroup','ParsedSecond','GroupOrder','LiteralRun','LiteralDashMode','OrderMain']:
 s=source(n)
 if n=='LiteralRun':s=s[:s.index('theorem run_single')]+'end ModeCommand.Literal\n'
 s=s.replace('import FileIngress','import ArgSyntax').replace('import LiteralArgs','import ArgSyntax').replace('ModeCommand.Literal','ClassLiteral')
 Path(n+'.lean').write_text(s)
