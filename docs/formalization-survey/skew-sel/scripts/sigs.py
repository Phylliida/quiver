import sys,re
# print declaration headers (up to ':=' ) of Lean files
for p in sys.argv[1:]:
    L=open(p).read().split('\n')
    print('==',p.split('/')[-1])
    i=0
    while i<len(L):
        l=L[i]
        if re.match(r'^(private )?(theorem|lemma|def|structure|noncomputable def|abbrev|class) ',l):
            out=[l]; j=i
            while ':=' not in L[j] and ' where' not in L[j] and j<i+12:
                j+=1; out.append(L[j])
            s=' '.join(x.strip() for x in out)
            s=s.split(':=')[0]
            print(s[:400])
            i=j
        i+=1
