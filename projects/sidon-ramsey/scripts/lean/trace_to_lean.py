#!/usr/bin/env python3
"""Decode a pack_v3 trace (SRTRACE1) into Lean data for Stats.SidonRamsey.check.

usage: trace_to_lean.py FILE.trc NAMESPACE > Out.lean
Writes `def data : List (List Nat × Rec × List Rec)` (per profile: root record, task records in task order)
plus `n`, `k`, `refl`. Untrusted: the Lean checker re-verifies everything it is given.
"""
import sys

def varint(b, i):
    v = s = 0
    while True:
        x = b[i]; i += 1
        v |= (x & 127) << s; s += 7
        if not x & 128: return v, i

def rec(b, i):
    c = chr(b[i]); i += 1
    if c == 'L': return 'Rec.leaf', i
    if c in '0234': return 'Rec.p' + c, i
    if c == '5':
        nv = b[i]; i += 1
        return 'Rec.p5 [%s]' % ', '.join(str(x) for x in b[i:i + nv]), i + nv
    if c in 'Cc':
        _, i = varint(b, i)
        return 'Rec.clique %s' % ('true' if c == 'C' else 'false'), i + 8
    if c == 'B':
        kids = []
        while chr(b[i]) != 'E':
            r, i = rec(b, i); kids.append(r)
        return 'Rec.br [%s]' % ', '.join(kids), i + 1
    raise SystemExit('bad record %r at %d' % (c, i - 1))

def main():
    b = open(sys.argv[1], 'rb').read(); ns = sys.argv[2]
    assert b[:8] == b'SRTRACE1'
    n, k, refl = b[8], b[9], b[10]
    i = 12; prof = {}
    while i < len(b):
        t = chr(b[i]); d = b[i + 1]; parts = tuple(b[i + 2:i + 2 + d]); i += 2 + d
        tid, i = varint(b, i); i += 16
        ln, i = varint(b, i); body = b[i:i + ln]; i += ln
        r, j = rec(body, 0); assert j == len(body)
        P = prof.setdefault(parts, {'root': None, 'tasks': {}})
        if t == 'R': P['root'] = r
        else: P['tasks'][tid] = r
    print('import Stats.SidonRamsey.Check\n\nnamespace Stats.SidonRamsey.%s\nopen Stats.SidonRamsey\n' % ns)
    print('def n : Nat := %d\ndef k : Nat := %d\ndef refl : Bool := %s\n' % (n, k, 'true' if refl else 'false'))
    print('def data : List (List Nat × Rec × List Rec) := [')
    items = []
    for parts, P in prof.items():
        ts = P['tasks']; assert sorted(ts) == list(range(len(ts)))
        items.append('  ([%s], %s,\n   [%s])' % (', '.join(map(str, parts)), P['root'], ',\n    '.join(ts[t] for t in range(len(ts)))))
    print(',\n'.join(items) + ']\n')
    print('end Stats.SidonRamsey.%s' % ns)

main()
