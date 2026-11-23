"""An optional balanced encoding of the identical bytes with local length proofs."""


def source(raw):
    out = ['import Editor.Header', 'namespace Tree']
    sizes = []
    for start in range(0, len(raw), 64):
        chunk = raw[start:start+64]
        k = len(sizes)
        out += [f'def b{k} : List UInt8 := [{",".join(map(str,chunk))}]',
                f'theorem h{k} : b{k}.length = {len(chunk)} := rfl']
        sizes.append(len(chunk))
    indices = list(range(len(sizes)))
    while len(indices) > 1:
        next_indices = []
        for i in range(0, len(indices), 2):
            a = indices[i]
            if i+1 == len(indices):
                next_indices.append(a)
                continue
            b = indices[i+1]
            k = len(sizes)
            n = sizes[a] + sizes[b]
            out += [f'def b{k} := b{a} ++ b{b}',
                    f'theorem h{k} : b{k}.length = {n} := by rw [b{k},List.length_append,h{a},h{b}]']
            sizes.append(n)
            next_indices.append(k)
        indices = next_indices
    k, = indices
    out += [f'def original : ByteArray := ⟨⟨b{k}⟩⟩',
            f'theorem size : original.size = {len(raw)} := h{k}']
    for i in (16, 17):
        out += [f'theorem b_{i} : original[{i}]! = {raw[i]} := by',
                f'  rw [getElem!_pos _ {i} (show {i} < original.size by rw [size]; decide)]', '  rfl']
    return '\n'.join([*out, 'end Tree',''])
