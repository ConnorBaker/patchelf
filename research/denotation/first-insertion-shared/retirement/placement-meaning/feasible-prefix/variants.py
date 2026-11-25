"""Compare complete rendering against projected reads at the identical gap candidates."""
from pathlib import Path


def render(source):
    begin=source.index("  let zeros : View")
    end=source.index("  let seen",begin)
    return (source[:begin]+source[end:]).replace("let plan := r.writes.foldl View.write base",
                                                "let plan := View.source (emit (r.base src) r.writes)")


def instrument(source, projected):
    source=source.replace("  let out := emit (r.base src) r.writes",
                          '  dbg_trace "CALLBACK_FINISH {r.next+r.stop-r.page} {r.writes.length}"\n  let out := emit (r.base src) r.writes')
    loop="  for gap in [least:room+1:8] do"
    source=source.replace(loop,'  dbg_trace "LIMITS {least} {room}"\n'+loop+'\n    dbg_trace "GAP {gap}"')
    start="    if let .ok r := atGap gap then"
    source=source.replace(start,start+'\n      dbg_trace "RESOURCE {gap}"')
    if projected:
        counter='''private def counted (tag : String) (v : View) : View :=
  {v with read := fun i j => dbgTrace s!"{tag} {min j v.size-i}" fun _ => v.read i j}

'''
        source=source.replace("def acquire",counter+"def acquire").replace("let original := View.source src",
                          'let original := counted "SOURCE" (View.source src)').replace("let plan := r.writes.foldl View.write base",
                          'let plan := counted "PROJECTED" (r.writes.foldl View.write base)')
    return source
