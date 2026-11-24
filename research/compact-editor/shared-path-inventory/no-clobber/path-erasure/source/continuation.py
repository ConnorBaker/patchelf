"""Construct the two guards from actual Main sources, abstracting their identical suffix."""
from pathlib import Path
import re, sys

def continuation(old, new):
    def part(s, start, end):
        return s[s.index(start):s.index(end, s.index(start))]

    def cut(s):
        admitted = part(s, '  if c.keepOld && edited != b then', '  let pathOutput := edited')
        rest = part(s, '  let pathOutput := edited', '  if check && paths.isSome then')
        i = rest.find('  if c.keepOld && (c.shrink || c.removePath)')
        tagged = rest[i:] if i >= 0 else ''
        first = part(s, '  let changePath :=', '  if c.keepOld && edited != b then')
        stripped = first.replace('  let mut keptPaths : Dynamic.Names := []\n', '').replace(
            '      if c.shrink then keptPaths := [(if c.forceRpath then 15 else 29,new)]\n', '')
        return admitted, tagged, stripped, rest[:i] if i >= 0 else rest, part(s, '  if check && paths.isSome then', '@[simp] private def withHeader')

    a, b = cut(old), cut(new)
    assert a[2:] == b[2:]
    assert not a[1] and 'pathOutput != b' in b[1]
    out = '''import OneInput
open Editor CommandLaw
open private Command Command.keepOld Command.removePath Command.shrink from Main
set_option linter.unusedVariables false
namespace KeptTransfer
'''
    for (admit, final, *_), label in [(a,'before'),(b,'after')]:
        out += '''private def '''+label+''' (b edited : ByteArray) (c : Command) (check : Bool) (oldPath : Option ByteArray)
    (keptPaths : Dynamic.Names) (saved : List (Header.Area × ByteArray))
    (remember : ByteArray → ByteArray → IO (Header.Area × ByteArray))
    (later : List (Header.Area × ByteArray) → (ByteArray → IO Unit) → IO α) : IO α := do
  let mut retired := saved
'''+admit+'''  let pathOutput := edited
  later retired fun edited => do
'''+''.join('  '+line for line in final.splitlines(True))+'''    pure ()
'''
    out += '''
/-- The supplied continuation may edit or refuse, change the emitted image's names,
    write to an enrolled stream, or publish a cache, and retains its entire IO result. -/
theorem samePhase (b : ByteArray) (c : Command) check oldPath target saved remember
    (later : List (Header.Area × ByteArray) → (ByteArray → IO Unit) → IO α) :
    before b b c check oldPath target saved remember later =
    after b b c check oldPath target saved remember later := by
  simp [before,after]

/-- Any changed flagged SHRINK/REMOVE phase was previously refused before later effects. -/
theorem priorRefusal (b out : ByteArray) (c : Command) (keep : Command.keepOld c = true)
    (changed : out ≠ b) oldPath target saved remember later (w) :
    (before b out c false oldPath target saved remember later : IO α) w =
      .error (IO.userError "requires SET or ADD with --no-clobber-old-sections") w := by
  simp [before,keep,changed,bne,bindIO]
  rfl
end KeptTransfer
'''
    # Imported private fields can be named explicitly. No rewriting of their values.
    return re.sub(r'\bc\.(keepOld|removePath|shrink)\b', r'(Command.\1 c)', out)

if __name__ == '__main__':
    old, new, output = map(Path, sys.argv[1:])
    output.write_text(continuation(old.read_text(), new.read_text()))
