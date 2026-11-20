# Returning the LOAD backing origin

The caller supplies the byte count. Each qualifying LOAD contributes a file origin; a second occurrence makes selection ambiguous even when both origins have the same value. The previous loop stored the requested count with every candidate. The successor stores each origin and reconstructs the final span using that same count. The change also gives callers a way to use the origin directly. [Original executable body](Backing754.lean)

For every field-provider function, ELF view, file size, virtual address and request length, Lean proves equality of the entire old and new `Except String Span` results. The proof relates the two accumulators by mapping every origin to a span of the requested size. It uses the standard list interpretation of a range loop and the core array singleton characterization. The historical comparison definition is the byte-identical old body with one declaration rename. It is definitionally equal to the old product separately. The successor proof imports the actual changed product. [Original binding](Original.lean) · [Equivalence](Eq.lean)

A zero-length request can succeed at the exclusive end of a LOAD, including a zero-length LOAD. Two owners there still cause ambiguity. A later partial covering row reports its error before the final ambiguity check, while an earlier out-of-file row stops the traversal before subsequent rows. All nine examples reached the real new projection. [Actual controls](cases.txt)

The old production tree is `f4e9d458` at `7542460`. The distinct comparison tree is `b1422aad` at `0a4fd0eb`. This comparison supplies reader equivalence, including error order. Runtime speed, absolute allocation and whole-patchelf savings need separate measurement. The equivalence and the old executable are research costs outside the product runtime imports.

From this directory, supply a built lean directory for each product and a fresh output path.

```sh
python3 replay.py --lean "$LEAN" --old "$PRODUCTION754/lean" --new "$ORIGIN_PRODUCT/lean" --out "$NEW_DIRECTORY"
```
