import re, sys
def remove_decl(s, name):
    lines = s.split('\n')
    idx = None
    for i,l in enumerate(lines):
        if re.match(r'^(lemma|theorem|def|noncomputable def) '+re.escape(name)+r'\b', l):
            idx = i; break
    if idx is None:
        print("not found", name); return s
    start = idx
    # include preceding docstring / omit lines
    j = idx-1
    while j >= 0 and (lines[j].startswith('omit ') or lines[j].startswith('open ') and lines[j].endswith(' in')):
        j -= 1
    # docstring block
    if j >= 0 and lines[j].rstrip().endswith('-/'):
        k = j
        while k >= 0 and not lines[k].lstrip().startswith('/--'):
            k -= 1
        start = k
    else:
        start = j+1
    # end
    e = idx+1
    while e < len(lines) and not re.match(r'^(lemma|theorem|def|noncomputable def|end|section|omit|variable|/-!|/--|@\[|open|include|namespace)\b', lines[e]) and not lines[e].startswith('/--') and not lines[e].startswith('/-!'):
        e += 1
    return '\n'.join(lines[:start] + lines[e:])
if __name__ == '__main__':
    p = sys.argv[1]
    s = open(p).read()
    for nm in sys.argv[2:]:
        s = remove_decl(s, nm)
    open(p,'w').write(s)
