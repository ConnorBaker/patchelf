"""Derive the complete schedule for the in-file NOTE carrier from the original GNU DSO."""

from pathlib import Path
import struct, os
import packages as cases


def check():
    for stem in ("plain56", "mixed56", "page4k56"):
        src = Path(stem + ".so")
        data = src.read_bytes()
        ps = cases.carrier.rows(data)
        ss = cases.carrier.STRUCTURE["cache"].sections(data)[2]
        ptOff, stOff = struct.unpack_from("<QQ", data, 32)
        assert ptOff == 64
        iNames = struct.unpack_from("<H", data, 62)[0]
        names = ss[iNames]
        base, note = next((i, p) for i, p in ps if p[0] == 4 and p[7] == 4)
        lbase, load = next(
            (i, p) for i, p in ps if p[0] == 1 and p[1] & 4 and p[2] == 0
        )
        pos = (load[2] + load[5] + 3) // 4 * 4
        va = load[3] + pos - load[2]
        desc = b"libz.so.1\0=" + os.fsencode(cases.carrier.NIX / "libz.so.1") + b"\0\0"
        rec = (
            struct.pack("<III6s2x", 6, len(desc), 0x63A86CB6, b"NixOS\0")
            + desc
            + bytes(-len(desc) % 4)
        )
        prior = data[note[2] : note[2] + note[5]]
        payload = prior + rec
        u64 = lambda n: struct.pack("<Q", n)
        later = [(lbase + k, u64(pos + len(payload) - load[2])) for k in (32, 40)]
        later += [
            (base + k, u64(v))
            for k, v in [
                (8, pos),
                (16, va),
                (24, va),
                (32, len(payload)),
                (40, len(payload)),
                (48, 4),
            ]
        ]
        newNames = data[names[4] : names[4] + names[5]] + cases.carrier.CACHE + b"\0"
        tableAt = (len(data) + len(newNames) + 7) // 8 * 8
        table = bytearray(data[stOff : stOff + 64 * len(ss)])
        struct.pack_into("<QQ", table, iNames * 64 + 24, len(data), len(newNames))
        last = struct.pack(
            "<IIQQQQIIQQ",
            names[5],
            7,
            2,
            va + len(prior),
            pos + len(prior),
            len(rec),
            0,
            0,
            4,
            0,
        )
        later += [
            (40, u64(tableAt)),
            (60, struct.pack("<H", len(ss) + 1)),
            (
                len(data),
                newNames + bytes(tableAt - len(data) - len(newNames)) + table + last,
            ),
        ]

        def emit(ws):
            out = bytearray(data)
            for p, raw in ws:
                out[p : p + len(raw)] = raw
            return bytes(out)

        got = Path(str(src) + ".cache1").read_bytes()
        assert emit([(pos, payload)] + later) == got
        d = Path(stem)
        d.mkdir(exist_ok=True)
        (d / "payload").write_bytes(payload)

        def store(name, ws):
            (d / name).write_text("\n".join(f"{p} {b.hex()}" for p, b in ws) + "\n")

        store("writes", later)
        # Discriminators isolate the published source assignments and page rights.
        # Remove read permission from the chosen first LOAD without changing its physical bytes.
        store("exec-only", later + [(lbase + 4, struct.pack("<I", 1))])
        # Change a byte read from the published NOTE after the initial payload write.
        store("clobber", later + [(pos + 12, b"X")])
        # A change to the adjacent unobserved byte leaves the carrier alone.
        store("adjacent", later + [(pos + len(payload), b"X")])
        (d / "info").write_text(f"{pos} {base}\n")
        print("forecast", stem, len(later) + 1, pos, len(payload), len(data), len(got))
        # The same LOAD tail realizes another command, with different later words.
        (dynamic,) = [s for s in ss if s[1] == 6]
        pool_index = dynamic[6]
        strings = ss[pool_index]
        pool = data[strings[4] : strings[4] + strings[5]]
        read = lambda cell: struct.unpack_from("<Q", data, cell)[0]
        words = {
            read(cell): cell + 8
            for cell in range(dynamic[4], dynamic[4] + dynamic[5], 16)
        }
        old_index = read(words[29])
        old_name = pool[old_index:].split(b"\0", 1)[0]
        assert (
            old_name == os.fsencode(cases.carrier.NIX) and read(words[5]) == strings[3]
        )
        request = old_name + b":$ORIGIN/unused/" + b"q" * 30
        erased = b"X" * len(old_name) + b"\0"
        new_pool = (
            pool[:old_index]
            + erased
            + pool[old_index + len(erased) :]
            + request
            + b"\0"
        )
        first = [(words[29], u64(len(pool))), (strings[4] + old_index, erased)]
        later = [(lbase + k, u64(pos + len(new_pool) - load[2])) for k in (32, 40)]
        later += [
            (stOff + 64 * pool_index + k, u64(value))
            for k, value in [(24, pos), (16, va), (32, len(new_pool))]
        ]
        later += [(words[5], u64(va)), (words[10], u64(len(new_pool)))]
        for table in (s for s in ss if s[1] == 2):
            for at in range(table[4], table[4] + table[5], table[9]):
                if (
                    data[at + 4] % 16 == 3
                    and int.from_bytes(data[at + 6 : at + 8], "little") == pool_index
                ):
                    later.append((at + 8, u64(va + read(at + 8) - strings[3])))
        result = emit(first + [(pos, new_pool)] + later)
        assert result == Path(str(src) + ".path1").read_bytes()
        (d / "new-pool").write_bytes(new_pool)
        store("before-pool", first)
        store("after-pool", later)
        print(
            "pool forecast",
            stem,
            len(first) + 1 + len(later),
            pos,
            len(new_pool),
            len(result),
        )
