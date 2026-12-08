# Decompress FlateDecode streams of a PDF and print the text-showing operators (rough text extraction).
import re, sys, zlib
data = open(sys.argv[1], 'rb').read()
out = []
for m in re.finditer(rb'stream\r?\n', data):
    start = m.end()
    end = data.find(b'endstream', start)
    if end < 0:
        continue
    chunk = data[start:end]
    try:
        dec = zlib.decompress(chunk)
    except Exception:
        try:
            dec = zlib.decompressobj().decompress(chunk)
        except Exception:
            continue
    if b'TJ' in dec or b'Tj' in dec:
        parts = re.findall(rb'\[(.*?)\]\s*TJ|\((.*?)\)\s*Tj', dec, re.S)
        line = []
        for a, b in parts:
            s = a if a else b
            for t in re.findall(rb'\(((?:\\.|[^\\)])*)\)|(-?\d+\.?\d*)', s):
                if t[0]:
                    line.append(t[0].decode('latin-1'))
                elif t[1] and float(t[1]) < -200:
                    line.append(' ')
            line.append('\n')
        out.append(''.join(line))
print('\n=====\n'.join(out))
