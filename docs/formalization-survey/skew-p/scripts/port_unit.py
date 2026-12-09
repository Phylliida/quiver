"""Port library Unit algorithm files to SkewP (symmetrizable). Usage: python3 port_unit.py <libfile> <outfile> <imports...>"""
import re, sys
lib, out = sys.argv[1], sys.argv[2]
imports = sys.argv[3:]
src = open(lib).read()
# body: from after 'variable {n : ℕ}' to final 'end QuiverMutation'
a = src.index('variable {n : ℕ}') + len('variable {n : ℕ}')
b = src.rindex('end QuiverMutation')
body = src[a:b]
doc = ''
m = re.search(r'/-!(.*?)-/', src, re.S)
if m: doc = m.group(1)
# namespaces: UnitAlgo -> keep structure but inside SkewP.UnitAlgoS
body = body.replace('namespace UnitAlgo\n', 'namespace UnitAlgoS\n\nopen QuiverMutation.UnitAlgo\n').replace('end UnitAlgo\n', 'end UnitAlgoS\n')
body = body.replace('open UnitAlgo\n', 'open UnitAlgoS\n').replace('open UnitAlgo in', 'open UnitAlgoS in')
subs = [
 (r'\bIsSkew\b', 'IsSymz ds'),
 (r'\bCompSys B\b', 'CompSysS ds B'),
 (r'\bAdmissible\b', 'AdmissibleS ds'),
 (r'\bDForm\b', 'DFormS ds'),
 (r'\bDmat\b', 'DmatS ds'),
 (r'\bsource_game_count\b', 'source_game_countS'),
 (r'\bcartan_restrict_pd\b', 'cartan_restrict_pdS'),
 (r'\bposDefZ_cartanOff_of\b', 'posDefZ_cartanOff_ofS'),
 (r'\bblock_radical\b', 'block_radicalS'),
 (r'\bancestor_radical\b', 'ancestor_radicalS'),
 (r'\bpivot_aT\b', 'pivot_aTS'),
 (r'\bgame2_noblock\b', 'game2_noblockS'),
 (r'\bdecideUnitC\b', 'decideUnitCS'),
 (r'\bdecideUnitC_', 'decideUnitCS_'),
 (r'\bcost_decideUnitC_le\b', 'cost_decideUnitCS_le'),
]
for x, y in subs:
    body = re.sub(x, y, body)
body = re.sub(r'mutateSeq_isSkew (\S+) (\S+)', r'((\2).mutateSeq \1)', body)
body = body.replace('theorem decideUnitCS_sound {n : ℕ}', 'theorem decideUnitCS_sound').replace('theorem decideUnitCS_complete {n : ℕ}', 'theorem decideUnitCS_complete')
hdr = '\n'.join('import ' + i for i in imports) + '\n\n/-!\n# (SKEWP port, skew-symmetrizable) ' + doc.strip().split('\n')[0].lstrip('# ') + \
 '\n\nMechanical port of `' + lib.split('/')[-1] + '` to skew-symmetrizable `B` (symmetrizer `ds`), see `SkewP/UnitAdmS.lean`.\nGuard `|b_ij| ≤ 4`, fuel `n^8 + 1`.\n-/\n\nnamespace QuiverMutation.SkewP\n\nopen Matrix Costed QuiverMutation.SignCohSym QuiverMutation.Skew\n\nvariable {n : ℕ} {ds : Fin n → ℤ}\n'
open(out, 'w').write(hdr + body + 'end QuiverMutation.SkewP\n')
