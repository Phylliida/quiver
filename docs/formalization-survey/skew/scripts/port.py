"""Mechanical first-pass port of an ST/ file to the species setting (SKEW agent).
Usage: python3 port.py SRC.lean DST.lean 'import line1' ['import line2' ...]
Renames identifiers token-wise (exact token or token followed by '_'/'.')."""
import re, sys
src, dst = sys.argv[1], sys.argv[2]
imports = sys.argv[3:]
s = open(src).read()
keys = ['HomSp','ExtSp','homDim','extDim1','delta','postC0','postC1','preC0','preC1','homPost','extPost',
 'homPre','extPre','SES','C0','C1','connPost','connPre','IsTri','SRep','IsExc','IsExcSeq','IsNoncrossing',
 'kerRep','cokerRep','imRep','kerIncl','cokerProj','imIncl','imProj','kerSES','cokerSES','imSESLeft',
 'imSESRight','RepIso','simpleRep','isoE0','isoE1','iso_comm','powLeftE0','powLeftE1','powRightE0','powRightE1',
 'EndDiv']
special = {'extDim1':'extDimS','delta':'deltaS','SES':'SESS','EndDiv':'EndDivS'}
def newname(k): return special.get(k, k+'S')
# Rep k B0 first
s = s.replace('Rep k B0', 'RepS S')
s = re.sub(r'\(k := k\) \(B0 := B0\)', '(S := S)', s)
s = re.sub(r'\(B0 := B0\)', '(S := S)', s)
s = re.sub(r'\(k := k\)', '', s)
s = s.replace('Rep.dimv', 'RepS.dimv').replace('Rep.pow', 'RepS.pow')
for k in sorted(keys, key=len, reverse=True):
    nk = newname(k)
    s = re.sub(r"(?<![A-Za-z0-9_'.])" + k + r"(?=[^A-Za-z0-9']|$)", nk, s)
    # dotted/qualified occurrences like SES.foo or x.SES (keep generic): handle 'Foo.' prefix after a dot too
    s = re.sub(r"(?<=\.)" + k + r"(?=[^A-Za-z0-9_']|$)", nk, s)
s = s.replace('namespace QuiverMutation.ST', 'namespace QuiverMutation.Skew')
s = s.replace('end QuiverMutation.ST', 'end QuiverMutation.Skew')
s = s.replace('variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}', 'variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n}')
post = {'mem_HomSp':'mem_HomSpS','euler_general':'euler_generalS','imInclS_comp_imProj':'imInclS_comp_imProjS',
  'dimv_pow':'dimv_powS','deltaS_comp_postC0':'delta_comp_postC0S','deltaS_comp_preC0':'delta_comp_preC0S',
  'dimv_simpleRep':'dimv_simpleRepS','finrank_simpleRep':'finrank_simpleRepS','comp_kerIncl':'comp_kerInclS',
  'dimv_kerRep':'dimv_kerRepS','dimv_cokerRep':'dimv_cokerRepS','dimv_imRep':'dimv_imRepS'}
for a,b in post.items():
    s = re.sub(r"(?<![A-Za-z0-9_'.])" + a + r"(?![A-Za-z0-9'])", b, s)
lines = s.split('\n')
lines = [l for l in lines if not l.startswith('import QuiverMutation.ST')]
s = '\n'.join(imports) + '\n' + '\n'.join(lines)
open(dst, 'w').write(s)
