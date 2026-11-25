"""Open the exact original-only preparation before the tagged search, in a proof client."""
from hashlib import sha256
from pathlib import Path

HERE=Path(__file__).resolve().parent
PIN="838ba6a4bfc8815134e0738bb86e063c7e94ef081a6a6b3228d131e2f4098fb8"

def build(editor,work):
    src=(editor/"Editor/FirstRunpath.lean").read_bytes()
    version=sha256(src).hexdigest()
    assert version in (PIN,"1ad554c5f9cb620b1db99ef7c5993f2d4f30fa57db85ecee84feb6c99fd5a253")
    text=src.decode()
    start=text.index("  let f := format src",text.index("def acquire "))
    prefix="import Choice\nopen Editor Header Dynamic FirstRunpath CallbackSource\nnamespace FirstChoice\n"
    prefix+="def prepare (src path : ByteArray) (pathTag : Nat) : Except String Attempts := do\n"
    if version==PIN:
        stop=text.index("  for gap in [least:room+1:8]",start)
        body=text[start:stop]+"  return ⟨.ok ⟨[least:room+1:8],atGap,original,base,ps,worlds,support.ranges⟩,none⟩\n"
    else:
        stop=text.index("    for gap in gaps do",start)
        body=text[start:stop].replace("(gaps : Std.Legacy.Range) : Except String Resource","(gaps : Std.Legacy.Range) : Except String Domain")
        body+="    return ⟨gaps,atGap,original,base,ps,worlds,support.ranges⟩\n"
        second=text[text.index("  unless 8 ≤ room",stop):text.index("\n\nend CallbackSource",stop)]
        body+="  return ⟨attempt none [least:room+1:8],some (fun _ => do\n"+"\n".join("  "+line for line in second.splitlines())+")⟩\n"
    (work/"Source.lean").write_text(prefix+body+(HERE/"bridge.in").read_text())
