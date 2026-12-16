"""Audit declaration bodies and signatures, not filenames or module imports."""
from pathlib import Path
import sys,json
s=Path(sys.argv[1]);D={v[0]:v for v in map(json.loads,(s/'decls.jsonl').open())};roots,pending=json.loads((s/'roots.json').read_text());assert not pending
assert all('sorryAx' not in v[4] for v in D.values())
def closure(k):
    seen=set();todo=['QuiverMutation.'+k]
    while todo:
        x=todo.pop()
        if x in seen:continue
        seen.add(x)
        if D[x][7]:todo+=D[x][4]
    return {x for x in seen if D[x][7]}
def stats(k):
    ds=closure(k); print(k,len(ds),'local declarations across',len({D[x][1] for x in ds}),'modules');return ds
print('Plane entry modules',len(roots),'project constants',sum(v[7] for v in D.values()),'frontier',sum(not v[7] for v in D.values()))
a=stats('Plane.V3.passing');b=stats('Plane.V3.order_complete');c=stats('Plane.Laurent.order_complete');d=stats('Plane.Free.projected_in_P')
print('local declarations unique to old vs new selection proof:',len(c-b),len(b-c))
print('old projected solver includes new theorem?', 'QuiverMutation.Plane.V3.order_complete' in d)
assert a<=b
for k in ['signstable_plus_cls','select_exists_lambda_cls','select_exists_cls','eventual_sign_cls','stable_C_plus\'','perron_limit_plus','select_pass_cls','Plane.Laurent.order_complete']:
    print(k,'old', 'QuiverMutation.'+k in c, 'new','QuiverMutation.'+k in b);assert 'QuiverMutation.'+k not in b
for k in ['Plane.V3.step','Plane.V3.all_paths','Plane.V3.wall_tail','Plane.V3.forward','Plane.V3.positive_solve','thmP','seed_of_frame']:
    assert 'QuiverMutation.'+k in b
e=stats('Plane.Free.Scalar.all_descents_seven');f=stats('Plane.Free.Scalar.descent_seven')
assert f <= e
for k in ['Free.sharp_start','Free.Scalar.paid','Free.Scalar.same','Free.Scalar.jump_pay','Free.Scalar.loop_pay','Free.Scalar.descents_spec']:
    assert 'QuiverMutation.Plane.'+k in e,k
assert 'QuiverMutation.Plane.Free.Scalar.all_descents_seven' not in d
assert 'QuiverMutation.Plane.Free.projectedC_cost' not in e
assert all(x in roots for x in ['QuiverMutation.Plane.Free.ScalarAudit','QuiverMutation.Plane.V3'])
print('Scalar and bit-meter endpoints are separate; no sorryAx references.')
g=stats('Plane.Free.Sample.one_sample')
for k in ['Ledger.Account.next','Ledger.Account.wide','Ledger.loop_zero','Sample.exact_sign','Sample.bills','Sample.discrepancy','Sample.audit_fees']:
    assert 'QuiverMutation.Plane.Free.'+k in g,k
assert 'QuiverMutation.Plane.Free.Scalar.all_descents_seven' not in g
assert 'QuiverMutation.Plane.Free.Sample.one_sample' not in e|d
print('One-sample discrepancy proof audited separately.')
