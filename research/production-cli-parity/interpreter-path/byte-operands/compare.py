"""Check kernel-visible behavior of a public editor against the upstream control."""
import argparse
import json
from pathlib import Path

parser = argparse.ArgumentParser()
for name in ("upstream", "edited", "roles"):
    parser.add_argument("--" + name, type=Path, required=True)
args = parser.parse_args()
source = json.loads(args.upstream.read_text())["results"]
actual = json.loads(args.edited.read_text())["results"]
assert set(source) == set(actual)
def mapped(row):
    result = row["loaded"]
    return (result.get("rc"), result.get("errno"),
            bytes.fromhex(result.get("stdout", "")).rsplit(b"/", 1)[-1])
for name, row in actual.items():
    oracle = source[name]
    assert row["rc"] == oracle["rc"] == 0, name
    assert row["stdout"] == oracle["stdout"], name
    assert row["printed"] == oracle["printed"], name
    assert row["kernel"][1:] == oracle["kernel"][1:], name
    assert mapped(row) == mapped(oracle), name
    if name == "embedded":
        assert row["kernel"][0] == oracle["kernel"][0], name
assert mapped(actual["raw"]) != mapped(actual["genuine"])
roles = json.loads(args.roles.read_text())
for name in ("width", "terminal", "first"):
    assert roles[name]["edit"][0] == 0 and roles[name]["loaded"][0] == 0, name
    assert bytes.fromhex(roles[name]["loaded"][1]).endswith(b"\xff\n"), name
assert bytes.fromhex(roles["split-existing"]["original_process"][1]).endswith(b"/ld-a\n")
assert bytes.fromhex(roles["split-existing"]["loaded"][1]).endswith(b"/ld-linux-aarch64.so.1\n")
assert bytes.fromhex(roles["split-new"]["loaded"][1]).endswith(b"/ld-b\n")
assert roles["no-program"]["edit"][0] != 0 and roles["no-program"]["untouched"]
print(f"{len(actual)} operand cases and {len(roles)} program/section cases passed.")
