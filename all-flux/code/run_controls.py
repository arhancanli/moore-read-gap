#!/usr/bin/env python3
"""run the red controls on both verifiers and compare with the expected outcome.  run_controls.py prefixes(comma) logfile [threads]
outcome: VERIFIED, block (some positivity test failed), F2, F3, F2F3 (only prices failed), rule (input rule), CRASH.  A crash never counts as a refusal."""
import sys, os, re, subprocess, time
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__))
red = os.path.join(here, '..', 'cert', 'red')
pre = tuple(sys.argv[1].split(','))
out = open(os.path.join(here, '..', sys.argv[2]), 'w')
par = int(sys.argv[3]) if len(sys.argv) > 3 else 1
jobs = [(n, e, v) for n, e in (l.split() for l in open(os.path.join(red, 'expect.txt'))) if n.startswith(pre) for v in 'AB']


def run(j):
    n, e, v = j
    t = time.time()
    r = subprocess.run([sys.executable, '-I', os.path.join(here, 'ver%s.py' % v), os.path.join(red, n + '.json.gz')], capture_output=True, text=True).stdout
    line = [l for l in r.splitlines() if re.match(v + ' (point|segment)', l)]
    why = ''
    got = 'CRASH'
    m = re.search(r'REFUSED by an input rule: (.*)', r)
    if m:
        got, why = 'rule', m[1]
    elif re.search('^RESULT ' + v + r' .*VERIFIED', r, re.M):
        got = 'VERIFIED'
    elif re.search('^RESULT ' + v + r' .*REFUSED', r, re.M) and line:
        why = re.search(r'failed (\[.*?\])(?: |$)', line[-1] + ' ')[1]
        got = 'block' if re.search(r'\([456], ', why) else ('F2' if 'F2' in why else '') + ('F3' if 'F3' in why else '')
    ok = got == e or (e == 'any' and got not in ('CRASH', 'VERIFIED'))
    nums = re.search(r'g>=\S+ F3=\S+', line[-1])[0] if line else ''
    s = '%s %-13s expected %-8s got %-8s %s  %s %s [%.0fs]' % (v, n, e, got, 'as expected' if ok else 'WRONG', nums, why, time.time() - t)
    print(s, file=out, flush=True)
    return ok


print('START', time.strftime('%F %T'), file=out, flush=True)
with ThreadPoolExecutor(par) as ex:
    res = list(ex.map(run, jobs))
print('RESULT controls', sys.argv[1], 'as expected', sum(res), 'of', len(res), time.strftime('%F %T'), file=out, flush=True)
