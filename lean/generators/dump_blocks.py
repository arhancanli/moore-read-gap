#!/usr/bin/env python3
"""Runs the exact part of progA.py (read only) and dumps the 63 matrices of (F1) as integer matrices, with size statistics.
usage: dump_blocks.py <folder with progA.py and cert_mr.json.gz> <out.json>"""
import sys, json, math, time
from fractions import Fraction as Fr
src, out = sys.argv[1], sys.argv[2]
code = open(src + '/progA.py').read()
i = code.index('# ---- (F2) and (F3), ball arithmetic')
code = code[:i]
a = "if not ldl(S): fail(f'block {n,D} not positive'); info.append((n,D))"
assert a in code
code = code.replace(a, "DUMP.append((n,D,S,R,tau))")
sys.argv = ['progA.py', src + '/cert_mr.json.gz']
g = {'DUMP': [], '__name__': 'x'}
t0 = time.time(); exec(compile(code, 'progA', 'exec'), g)
res = []
for n, D, S, R, tau in g['DUMP']:
    num, den = S.numer_denom(); M = [[int(x) for x in r] for r in num.tolist()]; den = int(den)
    c = math.gcd(*[x for r in M for x in r]); M = [[x // c for x in r] for r in M]
    res.append(dict(n=n, D=D, r=len(M), scale=[str(c), str(den)], M=[[str(x) for x in r] for r in M],
        bits=max(abs(x).bit_length() for r in M for x in r), denbits=den.bit_length(), Rrows=R.nrows(), lab=tau.nrows(),
        Rbits=max(abs(int(x)).bit_length() for r in R.tolist() for x in r)))
json.dump(res, open(out, 'w'))
print('blocks', len(res), 'time', round(time.time() - t0, 1))
for x in res:
    if x['r'] >= 9 or x['D'] in (0, 2): print({k: x[k] for k in ('n', 'D', 'r', 'bits', 'denbits', 'Rrows', 'lab', 'Rbits')})
cert = g['cert']; w = 0; gr = 0; mt = 0; rowsbits = 0
for F in cert['families']:
    m, r = len(F['ops']), len(F['rows']); w += r * m * m; gr += m * m; rowsbits = max([rowsbits] + [abs(x).bit_length() for q in F['rows'] for x in q])
    mt += sum(len(z) for z in [g['matchings'](tuple(a[0]), tuple(b[0])) for a in F['ops'] for b in F['ops']])
print('gram mult-adds', w, 'gram entries', gr, 'normal-ordering terms', mt, 'row entry bits', rowsbits, 'Gh entries', len(g['Gh']),
      'max bits', max(abs(v).bit_length() for v in g['Gh'].values()), 'Ghat sizes', max(x.nrows() for x in g['Ghat'].values()))
# cost of the congruences tk^T Ghat tk over all blocks and levels
cost = 0; psi = 0
for (n, D), r in g['Rk'].items():
    for M in range(D, g['cap'][n] + 1):
        if (n, M) in g['Ghat']:
            l = g['Ghat'][n, M].nrows(); s = len(g['states'](n, M)[0]); cost += l * l * r + l * r * r; psi += l * s * r
print('congruence mult-adds', cost, 'overlap mult-adds (dense)', psi)
