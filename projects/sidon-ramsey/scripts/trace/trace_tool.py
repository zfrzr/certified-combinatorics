#!/usr/bin/env python3
"""Inspect / mutate packing-tree traces (format: README.md). Not part of the trusted base.
usage: trace_tool.py stats FILE...
       trace_tool.py mutate KIND IN OUT [SEED]
KIND: dropchild | cover | reason | truncate | dropchunk | leafcount | leafhash | taskid | extrachild | leaf2prune
      | to2 | from2
exit 3 if the trace has no record the mutation applies to."""
import sys, random

def var(b, p):
    v = s = 0
    while True:
        x = b[p]; p += 1; v |= (x & 127) << s; s += 7
        if not x & 128: return v, p

def records(b, p, out):
    """parse one record starting at p; append (start, end, code) of it and its subrecords; return end"""
    start = p; c = chr(b[p]); p += 1
    if c in 'L0234': pass
    elif c == '5': p += 1 + b[p]
    elif c in 'Cc': _, p = var(b, p); p += 8
    elif c == 'B':
        while chr(b[p]) != 'E': p = records(b, p, out)
        p += 1
    else: raise ValueError('bad code %r at %d' % (c, p - 1))
    out.append((start, p, c))
    return p

def chunks(b):
    p = 12; res = []
    while p < len(b):
        st = p; typ = chr(b[p]); d = b[p + 1]; p += 2 + d
        _, p = var(b, p); p += 16
        ln, p = var(b, p); res.append(dict(start=st, type=typ, body=p, end=p + ln)); p += ln
    return res

def allrecs(b):
    out = []
    for ch in chunks(b):
        recs = []; e = records(b, ch['body'], recs)
        assert e == ch['end']
        out += [(s, e2, c, ch) for (s, e2, c) in recs]
    return out

def stats(files):
    tot = {}; nbytes = 0; nchunks = 0; leaves = 0
    for f in files:
        b = open(f, 'rb').read(); nbytes += len(b)
        for (s, e, c, ch) in allrecs(b):
            tot[c] = tot.get(c, 0) + 1
            if c in 'Cc': leaves += var(b, s + 1)[0]
        nchunks += len(chunks(b))
    nodes = sum(tot.values())
    print('bytes %d chunks %d records %d (%s) clique-leaves %d bytes/record %.2f' % (
        nbytes, nchunks, nodes, ' '.join('%s:%d' % kv for kv in sorted(tot.items())), leaves, nbytes / max(1, nodes)))

def mutate(kind, fin, fout, seed):
    rnd = random.Random(seed); b = bytearray(open(fin, 'rb').read()); recs = allrecs(bytes(b))
    def pick(cond):
        c = [r for r in recs if cond(r)]
        if not c: sys.exit(3)
        return rnd.choice(c)
    if kind == 'dropchild':        # delete one child record (with its subtree) of a branch node
        kids = []
        for (s, e, c, ch) in recs:
            if c == 'B':
                q = s + 1
                while chr(b[q]) != 'E':
                    sub = []; q2 = records(bytes(b), q, sub); kids.append((q, q2)); q = q2
        if not kids: sys.exit(3)
        s, e = rnd.choice(kids); del b[s:e]; fix_len(b, s, -(e - s))
    elif kind == 'extrachild':     # duplicate a child record
        kids = []
        for (s, e, c, ch) in recs:
            if c == 'B':
                q = s + 1
                while chr(b[q]) != 'E':
                    sub = []; q2 = records(bytes(b), q, sub); kids.append((q, q2)); q = q2
        if not kids: sys.exit(3)
        s, e = rnd.choice(kids); b[e:e] = b[s:e]; fix_len(b, s, e - s)
    elif kind == 'cover':          # P5 witness: drop one cover vertex or move it
        s, e, c, ch = pick(lambda r: r[2] == '5')
        nv = b[s + 1]; i = rnd.randrange(nv)
        if rnd.random() < 0.5:
            b[s + 2 + i] = (b[s + 2 + i] & 128) | ((b[s + 2 + i] & 127) + 1) % 127   # another point
        else:
            b[s + 2 + i] ^= 128     # other side of the bipartite graph
    elif kind == 'reason':
        # pack_v3 tests P0, P2, P5, P3, P4 in this order, so at a node closed by one of them every EARLIER
        # one is false: replace the code by an earlier one ('0' -> '3', which needs P2 false)
        s, e, c, ch = pick(lambda r: r[2] in '02534')
        order = '02534'; new = '3' if c == '0' else rnd.choice([x for x in order[:order.index(c)] if x != '5'])
        b[s:e] = new.encode(); fix_len(b, s, 1 - (e - s))
    elif kind in ('to2', 'from2'):
        # the checker's fast path for '2' children of a branch node (child list not built). to2: a child that
        # pack_v3 built and closed by a record that needs P2 false (B, C, 3) or that it tests after P2 (4, 5)
        # becomes '2'. from2: a '2' child becomes a record that needs P2 false (3, an empty branch, C) or L.
        kids = []
        for (s, e, c, ch) in recs:
            if c == 'B':
                q = s + 1
                while chr(b[q]) != 'E':
                    sub = []; q2 = records(bytes(b), q, sub); kids.append((q, q2, chr(b[q]))); q = q2
        kids = [x for x in kids if (x[2] in 'BC345') == (kind == 'to2') and (kind == 'to2' or x[2] == '2')]
        if not kids: sys.exit(3)
        s, e, c = rnd.choice(kids)
        new = b'2' if kind == 'to2' else rnd.choice([b'3', b'BE', b'C\x00' + bytes(8), b'L'])
        b[s:e] = new; fix_len(b, s, len(new) - (e - s))
    elif kind == 'leaf2prune':
        # claim a prune at a clique record (all prunes were false there), at a preNF clique record ('c':
        # P0 false) or at a leaf (NF = 0: no prune applies)
        s, e, c, ch = pick(lambda r: r[2] in 'CcL')
        new = '0' if c == 'c' else rnd.choice('0234')
        b[s:e] = new.encode(); fix_len(b, s, 1 - (e - s))
    elif kind == 'leafcount':
        s, e, c, ch = pick(lambda r: r[2] in 'Cc')
        v, p = var(bytes(b), s + 1)
        nv = bytearray(); w = v + rnd.choice([1, -1]) if v > 0 else 1
        while w >= 128: nv.append(w & 127 | 128); w >>= 7
        nv.append(w); b[s + 1:p] = nv; fix_len(b, s, len(nv) - (p - s - 1))
    elif kind == 'leafhash':
        s, e, c, ch = pick(lambda r: r[2] in 'Cc')
        b[e - 1 - rnd.randrange(8)] ^= 1 << rnd.randrange(8)
    elif kind == 'truncate':       # cut the file at a random position inside the last chunk
        ch = chunks(bytes(b))[-1]; cut = rnd.randrange(ch['start'] + 1, ch['end'])
        del b[cut:]
    elif kind == 'dropchunk':      # remove one task chunk
        cs = [c for c in chunks(bytes(b)) if c['type'] == 'T']
        if not cs: sys.exit(3)
        c = rnd.choice(cs); del b[c['start']:c['end']]
    elif kind == 'taskid':         # renumber a task chunk
        cs = [c for c in chunks(bytes(b)) if c['type'] == 'T']
        if not cs: sys.exit(3)
        c = rnd.choice(cs); p = c['start'] + 2 + b[c['start'] + 1]
        if b[p] & 128: sys.exit(3)
        b[p] = (b[p] + 1) % 128
    else: raise SystemExit('unknown kind')
    open(fout, 'wb').write(bytes(b))

def fix_len(b, pos, delta):
    """re-encode the length field of the chunk whose body contained pos (before the edit of size delta)"""
    p = 12
    while True:
        d = b[p + 1]; p += 2 + d; _, p = var(bytes(b), p); p += 16
        lp = p; ln, p = var(bytes(b), p)
        if pos < p + ln:
            nl = ln + delta; enc = bytearray()
            while nl >= 128: enc.append(nl & 127 | 128); nl >>= 7
            enc.append(nl); b[lp:p] = enc; return
        p += ln

if __name__ == '__main__':
    if sys.argv[1] == 'stats': stats(sys.argv[2:])
    elif sys.argv[1] == 'mutate': mutate(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]) if len(sys.argv) > 5 else 1)
