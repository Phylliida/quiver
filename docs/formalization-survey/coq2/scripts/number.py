# Theorem numbering of a LaTeX file: one counter per section shared by all theorem-like envs.
# Skips comments, \iffalse...\fi blocks and \hide{...} arguments (\newcommand{\hide}[1]{}).
import re,sys
envs="theorem proposition conjecture corollary lemma claim remark question example definition problem observation algorithm".split()
src=open(sys.argv[1]).read()
# strip comments (unescaped %)
lines=src.split('\n')
out=[]
for l in lines:
    m=re.search(r'(?<!\\)%',l)
    out.append(l if not m else l[:m.start()]+' '*(len(l)-m.start()))
s='\n'.join(out)
s=list(s)
txt=''.join(s)
# blank \hide{...}
i=0
res=list(txt)
for m in re.finditer(r'\\hide\{',txt):
    j=m.end(); d=1
    while d>0:
        if txt[j]=='{': d+=1
        elif txt[j]=='}': d-=1
        j+=1
    for k in range(m.start(),j):
        if res[k]!='\n': res[k]=' '
txt=''.join(res)
# blank \iffalse ... \fi (non-nested; \fi as a word)
res=list(txt)
for m in re.finditer(r'\\iffalse',txt):
    e=re.search(r'\\fi\b',txt[m.end():])
    for k in range(m.start(),m.end()+e.end()):
        if res[k]!='\n': res[k]=' '
txt=''.join(res)
sec=0;cnt=0
for i,l in enumerate(txt.split('\n'),1):
    st=l.lstrip()
    m=re.match(r'\\section(\*?)\{',st)
    if m and not m.group(1):
        sec+=1;cnt=0;print(i,"SECTION",sec,st[:70]);continue
    for m in re.finditer(r'\\begin\{('+'|'.join(envs)+r')\}',l):
        cnt+=1
        lab=re.search(r'\\label\{([^}]*)\}',l[m.end():]) or re.search(r'\\label\{([^}]*)\}',(txt.split('\n')+[''])[i])
        print(i,f"{m.group(1)} {sec}.{cnt}",lab.group(1) if lab else "")
