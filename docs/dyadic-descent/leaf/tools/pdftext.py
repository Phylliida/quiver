"""Crude PDF text extractor (no dependencies): inflate Flate streams, print Tj/TJ strings.
Usage: python3 -I pdftext.py file.pdf > out.txt
Page separation: prints '=== STREAM k' before each content stream that contains text operators."""
import re, sys, zlib

data = open(sys.argv[1], 'rb').read()
out = []
k = 0
for m in re.finditer(rb'stream\r?\n', data):
    start = m.end()
    end = data.find(b'endstream', start)
    if end < 0:
        continue
    raw = data[start:end]
    try:
        dec = zlib.decompressobj().decompress(raw)
    except Exception:
        continue
    if b'BT' not in dec or (b'Tj' not in dec and b'TJ' not in dec):
        continue
    k += 1
    out.append('=== STREAM %d' % k)
    line = []
    # tokens: strings (...) with escapes, TJ arrays, Td/TD/T*/Tm line breaks
    i = 0
    s = dec
    n = len(s)
    while i < n:
        c = s[i:i+1]
        if c == b'(':
            depth = 1; i += 1; buf = bytearray()
            while i < n and depth:
                ch = s[i]
                if ch == 0x5c:  # backslash
                    nx = s[i+1:i+2]
                    if nx in b'nrtbf':
                        buf += {b'n': b'\n', b'r': b'', b't': b'\t', b'b': b'', b'f': b''}[nx]; i += 2
                    elif nx != b"" and nx in b"01234567":
                        j = i+1; oct_ = b''
                        while j < n and len(oct_) < 3 and s[j:j+1] in b"01234567" and s[j:j+1] != b"":
                            oct_ += s[j:j+1]; j += 1
                        buf.append(int(oct_, 8) & 255); i = j
                    else:
                        buf += nx; i += 2
                    continue
                if ch == 0x28: depth += 1
                elif ch == 0x29:
                    depth -= 1
                    if depth == 0:
                        i += 1; break
                buf.append(ch); i += 1
            line.append(buf.decode('latin-1'))
            continue
        if c == b'[':
            i += 1; continue
        if c == b']':
            i += 1; continue
        m2 = re.match(rb'-?\d+\.?\d*', s[i:i+20])
        if m2 and c in b'-0123456789.':
            val = m2.group(0)
            try:
                if float(val) < -200 and line:
                    line.append(' ')
            except ValueError:
                pass
            i += len(val); continue
        m3 = re.match(rb'(Td|TD|T\*|Tm|ET)\b', s[i:i+3])
        if m3:
            if line:
                out.append(''.join(line)); line = []
            i += len(m3.group(0)); continue
        i += 1
    if line:
        out.append(''.join(line))
print('\n'.join(out))
