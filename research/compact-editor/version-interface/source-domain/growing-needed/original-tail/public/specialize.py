"""Specialize registered Wheel stage/file code only at the named evidence providers."""
from pathlib import Path
import sys
w=Path(sys.argv[1])
src=(w/'WheelStage.lean').read_text()
ns=src[:src.index('namespace Wheel')].replace('import WheelOperands','import GrowthGeometry\nimport WheelStage')
bb=src[src.index('def ticket ('):src.index('def second (')].replace('def ticket (','def sourceTicket (')
bb=bb.replace('  let ⟨move,placed⟩ ← acquire (place v src pool none (some support) false)','  let ⟨move,placed⟩ ← TailGrowth.fromRoom v src pool support.1 support.2')
bb=bb.replace('  let ⟨fresh,geom⟩ ← predicted src ws\n  let ⟨stored⟩ ← verified (Image.pool fresh = pool)','''  let ⟨table,original⟩ ← acquire (readDirectory src)
  let ⟨fixed⟩ ← TableTransport.directories src ws pool.size
  have good : readDirectory (emit src ws) = .ok (TableTransport.proposal v pool.size table) := by
    obtain ⟨_,_,_,_,_⟩ := fixed; simp_all
  let ⟨fresh,geom,stored⟩ ← TableTransport.structural src ws table v pool old good''')
end=src[src.index('def second ('):].replace('def second (','def sourceSecond (').replace('ticket src old new','sourceTicket src old new')
(w/'SourceStage.lean').write_text(ns+'namespace Wheel\n'+bb+end)
src=(w/'WheelFile.lean').read_text()
ns=src[:src.index('namespace Wheel')].replace('import WheelStage','import SourceStage\nimport WheelFile')
ns=ns.replace('import ProjectedPath','import NamedGrowth')
body=src[src.index('def construct ('):].replace('def construct (','def fromSource (').replace('← second mid','← sourceSecond mid')
body=body.replace('← retainedPath mid secondWrites path.toUTF8','← TableTransport.retainedFrom mid old.toUTF8 new.toUTF8 secondWrites path.toUTF8')
(w/'SourcePublication.lean').write_text(ns+'namespace Wheel\n'+body)
