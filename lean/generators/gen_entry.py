#!/usr/bin/env python3
"""Writes the data and check files for the entries of the 63 blocks of (F1), from the public certificate.
usage: gen_entry.py <folder with progA.py and cert_mr.json.gz> <blocks.json of dump_blocks.py> <outdir>
Writes MREData.lean (families, blocks), MREGram.lean and MREGramOK.lean (Gram matrices), MREnt<n>_<D>.lean (one per block), mre.json
(numbers for the final comparison).  Everything written is checked by Lean."""
import sys, json, math, time
from fractions import Fraction as Fr
from collections import OrderedDict
src, bj, out = sys.argv[1:4]
f = math.factorial
code = open(src + '/progA.py').read(); code = code[:code.index('# ---- (F2) and (F3), ball arithmetic')]
code = code.replace("if not ldl(S): fail(f'block {n,D} not positive'); info.append((n,D))", "DUMP.append((n,D,S,R,tau))")
sys.argv = ['progA.py', src + '/cert_mr.json.gz']; g = {'DUMP': [], '__name__': 'x'}; exec(compile(code, 'progA', 'exec'), g)
cert, cap = g['cert'], g['cap']; bl = {(b['n'], b['D']): b for b in json.load(open(bj))}
def mat(A, B):
    if not A: return [(1, tuple(B), ())]
    o = []; a = A[0]
    for c, x, y in mat(A[1:], B):
        o.append((c, x, (a,) + y))
        o += [(c * f(a), x[:l] + x[l+1:], y) for l, b in enumerate(x) if a == b]
    return o
# ---- families
fams = []
for F in cert['families']:
    gr = OrderedDict()
    for I, J, p, e in F['ops']: gr.setdefault(tuple(I), []).append((tuple(J), p, 40 - e))
    grps = []
    for I, l in gr.items():
        m0 = {p + sum(J) for J, p, e in l}; assert len(m0) == 1 and len({len(J) for J, p, e in l}) == 1
        grps.append((I, m0.pop(), [(J, e) for J, p, e in l]))
    m = len(F['ops']); G = [[0] * m for _ in range(m)]
    for r in F['rows']:
        for i, a in enumerate(r):
            if a:
                Gi = G[i]
                for j, b in enumerate(r): Gi[j] += a * b
    fams.append(dict(grps=grps, m=m, rows=[sum((x + 2**43) << (44 * i) for i, x in enumerate(r)) for r in F['rows']], G=G))
print('families', time.time() - g['t0'], flush=True)
# ---- blocks
def sortlab(s, D):
    if s == 1: return [[[(a,)]] for a in range(D + 1)]
    if s == 2: return [[[(a, b)] for b in range(a, D + 1 - a)] for a in range(D // 2 + 1)]
    return [[[(a, b, c) for c in range(b, D + 1 - a - b)] for b in range(a, (D - a) // 2 + 1)] for a in range(D // 3 + 1)]
def decs(A):
    return [(a, tuple(sorted(A[:j] + (a - 1,) + A[j+1:]))) for j, a in enumerate(A) if a]
blocks = []
for n, D, S, R, tau in g['DUMP']:
    s = n - 3; r = R.ncols(); K = cap[n] - D; b = bl[n, D]; M = [[int(x) for x in q] for q in b['M']]
    k = [(M[i][i].bit_length() + 1) // 2 for i in range(r)]; kk = max(k); A = [[M[i][j] << (2 * kk - k[i] - k[j]) for j in range(r)] for i in range(r)]
    ix = g['X'](n, D)[1]; t = [[int(x) for x in q] for q in tau.tolist()]; gg = math.gcd(*[x for q in t for x in q])
    t = [[(x // gg) << (kk - k[j]) for j, x in enumerate(q)] for q in t]
    lab = sortlab(s, D); w = max(abs(x) for q in t for x in q).bit_length() + 1; w += -w % 4
    T0 = {A_: t[ix[D - sum(A_), A_]] for q in lab for p in q for A_ in p}
    U = [2**w]; [U.append(3 * (D + j + 1) * U[-1]) for j in range(K)]
    wts = [n**(K - j) * f(K) // f(j) for j in range(K + 1)]
    blocks.append(dict(n=n, s=s, D=D, r=r, K=K, w=w, T0=T0, lab=lab, U=U, wts=wts, A=A, S=S, gg=gg, k=k, kk=kk, scale=b['scale']))
def bd(F, b):
    t = 0; s = b['s']
    for I, m0, o in F['grps']:
        for I2, m2, o2 in F['grps']:
            for c, x, y in mat(I, I2):
                if len(x) + len(o[0][0]) == s and m0 + sum(x) == m2 + sum(y) >= b['D']: t += len(o) * len(o2) * c * b['wts'][m0 + sum(x) - b['D']] * b['U'][m0 + sum(x) - b['D']]**2
    return t
for b in blocks:
    b['bd'] = [bd(F, b) for F in fams]; w = (sum(b['bd']) << 175).bit_length() + 8; b['wS'] = w + -w % 4; B = 1 << b['wS']; r = b['r']
    def tabs(C):
        T = {A: sum(x * C**i for i, x in enumerate(v)) for A, v in b['T0'].items()}; L = [T]
        for j in range(1, b['K'] + 1):
            M = b['D'] + j; N = {}
            for q in sortlab(b['s'], M):
                for p in q:
                    for A in p: N[A] = 3 * (M - sum(A)) * L[-1].get(A, 0) + sum(a * L[-1].get(A2, 0) for a, A2 in decs(A))
            L.append(N)
        return L
    b['tu'] = tabs(B**r); b['tv'] = tabs(B)
print('tables', time.time() - g['t0'], 'digits', [b['wS'] for b in blocks][::6], 'base bits', [b['w'] for b in blocks][::6], flush=True)
def val(F, b):
    tot = 0; st = 0; s = b['s']; D = b['D']; i0 = 0; off = []; q = 0
    for I, m0, o in F['grps']: off.append(q); q += len(o)
    for (I, m0, o), i0 in zip(F['grps'], off):
        pl = []
        for (I2, m2, o2), j0 in zip(F['grps'], off):
            for c, x, y in mat(I, I2):
                M = m0 + sum(x)
                if len(x) + len(o[0][0]) == s and M == m2 + sum(y) >= D:
                    pl.append((c * b['wts'][M - D], x, b['tu'][M - D], j0, [b['tv'][M - D].get(tuple(sorted(J + y)), 0) << e for J, e in o2]))
        for i, (J, e) in enumerate(o):
            Gi = F['G'][i0 + i]
            for c, x, T, j0, vs in pl:
                tot += (c << e) * T.get(tuple(sorted(J + x)), 0) * sum(a * v for a, v in zip(Gi[j0:j0 + len(vs)], vs)); st += len(vs) + 6
    return tot, st
for F in fams:
    F['val'], F['st'] = zip(*[val(F, b) for b in blocks])
print('values', time.time() - g['t0'], 'steps', sum(sum(F['st']) for F in fams), flush=True)
# ---- final comparison: q1 w w' + sum h t t' - q3 Kint = nu * pack(A)
fin = []
for i, b in enumerate(blocks):
    n, D, K, r = b['n'], b['D'], b['K'], b['r']; Ki = sum(F['val'][i] for F in fams); B = 1 << b['wS']
    if n == 4: wl = [((-1)**(D - p) * math.comb(D, p) * 3**(D - p), (D - p,)) for p in range(D + 1)]; wd = 3**D; sc = Fr(1) / (6 * f(D) * Fr(4, 3)**D)
    elif n == 5: wl = [((-1)**(D-p) * math.comb(D, p) * 3**(D-p) * 2**p * math.comb(D - p, i), (i, D - p - i)) for p in range(D + 1) for i in range(D - p + 1)]; wd = 6**D; sc = Fr(1) / (12 * f(D) * Fr(5, 6)**D)
    else: wl = [((-1)**(D-p) * math.comb(D, p) * math.comb(D - p, i) * math.comb(D - p - i, j), (i, j, D - p - i - j)) for p in range(D + 1) for i in range(D - p + 1) for j in range(D - p - i + 1)]; wd = 1; sc = Fr(1, 36 * 6**D * f(D))
    al = {4: cert['a4'], 5: cert['a5'], 6: {}}[n]; ep = {4: {}, 5: cert['e5'], 6: cert['e6']}[n]
    kap = sc / wd**2 * (1 - Fr(cert['theta']) if n == 6 else 3 * (Fr(-1, 3) if n == 4 else Fr(-2, 3))**D + Fr(al.get(str(D), 0)))
    de = Fr(ep.get(str(D), 0)) / (g['LAMN'][n] if n > 4 else 1); q3 = Fr(3, n**(K + 1) * f(K) * 2**160)
    hl = [(de / (g['nrm'](A) * 6 * 3**(D - sum(A)) * f(D - sum(A))), A) for A in b['T0']] if de else []
    ev = lambda T: sum(c * T[tuple(sorted(A))] for c, A in wl)
    tot = kap * ev(b['tu'][0]) * ev(b['tv'][0]) + sum(h * b['tu'][0][A] * b['tv'][0][A] for h, A in hl) - q3 * Ki
    pA = sum(b['A'][i_][j] * B**(r * i_ + j) for i_ in range(r) for j in range(r)); nu = Fr(tot) / pA
    assert nu > 0 and nu == Fr(int(b['scale'][0]), int(b['scale'][1])) / b['gg']**2, (n, D)
    lam = math.lcm(kap.denominator, q3.denominator, nu.denominator, *[h.denominator for h, A in hl])
    fin.append(dict(n=n, D=D, K=K, lam=str(lam), q1=str(kap * lam), q3=str(q3 * lam), nu=str(nu * lam), h=[(str(h * lam), A) for h, A in hl], de=str(de), kap=str(kap), wS=b['wS'], r=r, w=b['w']))
print('all', len(fin), 'blocks agree with the matrices of MRBlocks', time.time() - g['t0'], flush=True)
# ---- Lean files
L = lambda l: '[' + ', '.join(l) + ']'
lit = lambda x: f'.ofNat 0x{x:x}' if x >= 0 else f'.negSucc 0x{-x-1:x}'
hd = 'set_option maxRecDepth 1000000\nnamespace MooreReadGap.Cert\n\n'
t = 'import MREntryDefs\n\n/-! Generated by gen_entry.py from cert_mr.json.gz: the 75 families and the overlaps of the basis vectors of the 63 blocks. -/\n\n' + hd
for i, F in enumerate(fams):
    t += f'/-- Family {i}: charge {cert["families"][i]["charge"]}, t = {cert["families"][i]["t"]}, {F["m"]} terms, {len(F["rows"])} operators. -/\ndef fam{i} : Fam where\n  grps := ' + L(['⟨' + L(map(str, I)) + f', {m0}, ' + L(['(' + L(map(str, J)) + f', {e})' for J, e in o]) + '⟩' for I, m0, o in F['grps']]) + '\n  rows := ' + L([f'0x{x:x}' for x in F['rows']]) + '\n'
nm = lambda b: f'blk{b["n"]}_{b["D"]}'
for b in blocks:
    t += f'def {nm(b)} : Blk := ⟨{b["s"]}, {b["D"]}, {b["K"]}, {b["r"]}, 0x{1 << b["w"]:x}, 0x{1 << b["wS"]:x}, ' + L([L([L([f'0x{sum((x + (1 << (b["w"] - 1))) << (b["w"] * i) for i, x in enumerate(b["T0"][A])):x}' for A in p]) for p in q]) for q in b['lab']]) + '⟩\n'
open(out + '/MREData.lean', 'w').write(t + '\nend MooreReadGap.Cert\n')
oG = 2**95
t = 'import MREData\n\n/-! Generated by gen_entry.py: the Gram matrices of the 75 families, one integer per row (digits in base 2^96, offset 2^95). -/\n\n' + hd
for i, F in enumerate(fams):
    t += f'def gr{i} : List ℕ := ' + L([f'0x{sum((x + oG) << (96 * j) for j, x in enumerate(r)):x}' for r in F['G']]) + '\n'
t += 'def fams : List (Fam × List ℕ) := ' + L([f'(fam{i}, gr{i})' for i in range(len(fams))]) + '\n'
open(out + '/MREGram.lean', 'w').write(t + '\nend MooreReadGap.Cert\n')
t = 'import MREGram\n\n/-! Generated: the listed Gram matrices are `Rᵀ R`, and the data are well formed. -/\n\n' + hd
t += ''.join(f'theorem gram{i} : (gOK (fam{i}, gr{i}) && fam{i}.wf) = true := by decide +kernel\n' for i in range(len(fams)))
open(out + '/MREGramOK.lean', 'w').write(t + '\nend MooreReadGap.Cert\n')
SEC = lambda n, D: 14.0 if n == 4 and D in (0, 2, 3, 22, 23) else 5.0   # target CPU seconds of one kernel theorem (memory: about 270 MB per second)
np = []
for i, b in enumerate(blocks):
    q = f'{b["n"]}_{b["D"]}'; parts = []; cur = []; cs = 0
    for j, F in enumerate(fams):
        c = 2e-4 * F['st'][i] + (1.5e-3 if b['s'] > 1 else 7e-4) * len(F['grps'])**2
        if cur and cs + c > SEC(b["n"], b["D"]): parts.append(cur); cur = []; cs = 0
        cur.append(j); cs += c
    parts.append(cur); np.append(len(parts))
    t = f'import MREGram\nset_option Elab.async false\n\n/-! Generated by gen_entry.py: the sum over all families for the block (n, D) = ({b["n"]}, {b["D"]}). -/\n\n' + hd
    for k, l in enumerate(parts):
        t += f'def fs{q}_{k} : List (Fam × List ℕ) := {L([f"(fam{j}, gr{j})" for j in l])}\ndef tot{q}_{k} : ℤ := {lit(sum(fams[j]["val"][i] for j in l))}\n'
        t += f'def bt{q}_{k} : ℕ := 0x{sum(b["bd"][j] for j in l):x}\ntheorem ent{q}_{k} : blkOK fs{q}_{k} blk{q} tot{q}_{k} bt{q}_{k} = true := by decide +kernel\n'
    open(out + f'/MREnt{q}.lean', 'w').write(t + '\nend MooreReadGap.Cert\n')
print('theorems', sum(np), np)
# ---- final theorems, one file per block
def chain(l): return ''.join(f'List.forall_mem_cons.mpr ⟨{x}, ' for x in l) + 'fun _ h => absurd h List.not_mem_nil' + '⟩' * len(l)
t = 'import MREntry4\nimport MREGramOK\n\n/-! Generated: all families are well formed and their Gram matrices are the listed ones. -/\n\n' + hd
t += 'theorem fams_ok : ∀ p ∈ fams, (gOK p && p.1.wf) = true :=\n  ' + chain([f'gram{i}' for i in range(len(fams))]) + '''
theorem fams_g : ∀ p ∈ fams, gOK p = true := fun p hp => by
  have h := fams_ok p hp
  simp only [Bool.and_eq_true] at h; exact h.1
theorem fams_w : ∀ p ∈ fams, p.1.wf = true := fun p hp => by
  have h := fams_ok p hp
  simp only [Bool.and_eq_true] at h; exact h.2

end MooreReadGap.Cert
'''
open(out + '/MREFams.lean', 'w').write(t)
fr = lambda x: f'({Fr(x).numerator} / {Fr(x).denominator})'
for i, b in enumerate(blocks):
    n, D, K, s = b['n'], b['D'], b['K'], b['s']; q = f'{n}_{D}'; F = fin[i]; al = {4: cert['a4'], 5: cert['a5'], 6: {}}[n].get(str(D), 0)
    kap = {4: f'(3 * (-1 / 3) ^ {D} + {fr(al)}) / (6 * (Nat.factorial {D} : ℝ) * (4 / 3) ^ {D} * (3 ^ {D}) ^ 2)',
           5: f'(3 * (-2 / 3) ^ {D} + {fr(al)}) / (12 * (Nat.factorial {D} : ℝ) * (5 / 6) ^ {D} * (6 ^ {D}) ^ 2)',
           6: f'(1 - {fr(cert["theta"])}) / (36 * 6 ^ {D} * (Nat.factorial {D} : ℝ))'}[n]
    qd = Fr(F['lam']) * Fr(F['de']); assert qd.denominator == 1
    t = f'import MREFams\nimport MREnt{q}\nimport MRBlocks{n if n < 6 else (6 if D <= 13 else 7)}\nimport Mathlib.Tactic.NormNum\n\n'
    t += f'/-! Generated by gen_entry.py: (F1) for the block (n, D) = ({n}, {D}). -/\n\n' + hd.replace('maxRecDepth 1000000', 'maxRecDepth 1000000\nset_option exponentiation.threshold 2000')
    t += f'def parts{q} : List (List (Fam × List ℕ) × ℤ × ℕ) := ' + L([f'(fs{q}_{k}, tot{q}_{k}, bt{q}_{k})' for k in range(np[i])]) + '\n'
    t += f'theorem fin{q} : finOK blk{q} (parts{q}.map fun q => q.2.1).sum (parts{q}.map fun q => q.2.2).sum ({F["q1"]}) {qd} {F["q3"]} {F["nu"]} M{q} = true := by\n  decide +kernel\n'
    t += f'/-- **(F1) at `n = {n}`, `D = {D}`**: target `κ`, price `δ = {F["de"]}`, all 75 families, levels `0..{K}`. -/\n'
    t += f'theorem F1_{q} {{t : Ov}} (ht : Deg {D} t) (x : ℕ → ℝ) (hx : ∀ L : List ℕ, L.length = {s} → L.sum ≤ {D} →\n    t ({D} - L.sum) L = Finset.sum (Finset.range {b["r"]}) fun i => x i * (col i (blk{q}.co L) : ℝ)) :\n'
    t += f'    0 ≤ F1 (fams.map Prod.fst) {s} {D} {K} ({kap}) {fr(F["de"])} t := by\n'
    t += f'  have hp : parts{q}.flatMap (fun q : List (Fam × List ℕ) × ℤ × ℕ => q.1) = fams := rfl\n'
    t += f'  have h := parts_sound (b := blk{q}) parts{q} (fun q hq p h => fams_g p (hp ▸ List.mem_flatMap.mpr ⟨q, hq, h⟩))\n    ({chain([f"ent{q}_{k}" for k in range(np[i])])})\n  rw [hp] at h\n'
    t += f'  refine F1_nonneg (b := blk{q}) (lam := {F["lam"]}) (fun f hf => ?_) h.1 h.2 fin{q} pos{q} (by norm_num) ?_ ?_ ?_ ht x hx\n'
    t += f'  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf\n    exact fams_w p hp\n  · norm_num [Nat.factorial]\n  · norm_num\n'
    t += f'  · show _ * (3 / ((({s} : ℕ) : ℝ) + 3) * (1 / 2 ^ 160)) = _ * (((({s} : ℕ) : ℝ) + 3) ^ {K} * ((Nat.factorial {K} : ℕ) : ℝ))\n    norm_num [Nat.factorial]\n'
    open(out + f'/MREFin{q}.lean', 'w').write(t + '\nend MooreReadGap.Cert\n')
json.dump(dict(fin=fin, parts=np, blocks=[(b['n'], b['D']) for b in blocks], cost=[sum(F['st'][i] for F in fams) for i in range(len(blocks))]), open(out + '/mre.json', 'w'))
print('files written, time', round(time.time() - g['t0']))
