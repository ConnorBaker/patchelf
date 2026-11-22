"""Time isolated observers after their shared inputs have been acquired."""
import json
import subprocess


def measure(work, sdk, env, output):
    records = []
    modes = ['wire', 'original', 'wire-shared', 'projection-shared']
    for repeat in range(3):
        for offset in ['43', '40']:
            for mode in (modes if repeat % 2 == 0 else reversed(modes)):
                process = subprocess.run(
                    [sdk / 'lean', '--run', 'Measure.lean', work / ('src' + offset), mode],
                    cwd=work, env=env | {'MIMALLOC_SHOW_STATS': '1'},
                    capture_output=True, check=True, text=True,
                )
                value, before, after = process.stdout.strip().splitlines()
                accepted, duration = value.split()
                assert accepted == str(offset == '43').lower() and int(duration) > 100_000
                memory = [line.strip() for line in process.stderr.splitlines()
                          if line.startswith(('  reserved:', ' committed:', '   process:'))]
                records.append(dict(run=repeat+1, offset=offset, mode=mode,
                                    accepted=accepted == 'true', ns=int(duration),
                                    before=before, after=after, processHeap=memory))
    output.write_text(json.dumps(records, indent=2) + '\n')
