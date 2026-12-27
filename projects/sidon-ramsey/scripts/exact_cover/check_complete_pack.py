#!/usr/bin/env python3
"""Completeness check for pack runs (plain, --sub2, --subpart or --part split).

usage: check_complete_pack.py [--part P N] LOG...

A task t is complete iff a line 'task t/T done ... result none' exists, or a line 'nsub t S ...' exists and every
subtask 'sub t:s done ... result none' (s = 0..S-1) exists, over the union of the logs. With --part P N only the
tasks t with t % N == P are required. Prints COMPLETE (or PART-COMPLETE) and exits 0 only if
  - lines are grouped by their header with part=/subpart= removed (a run = n, k, profile, T, engine and
    options); every run must be complete on its own, so logs of different options never complete each other,
  - no header records leafskip=1 (leaves not tested) and every header records leafskip= (older logs cannot
    be told apart from --leafskip runs and are refused unless --allow-old-header is given),
  - T >= 1, or T = 0 and the log has the run's 'end profile ... result none' line (with no tasks the search
    never writes a task line, so a FOUND at the root, e.g. N_F = 0, would otherwise go unseen),
  - no line anywhere reports FOUND, and every required task is complete.
Exit code 0 = complete, 1 = incomplete or refused, 2 = usage error.
"""
import sys, re


def main(argv):
    part = None; allow_old = False; files = []
    i = 0
    while i < len(argv):
        if argv[i] == '--part' and i + 2 < len(argv): part = (int(argv[i + 1]), int(argv[i + 2])); i += 3
        elif argv[i] == '--allow-old-header': allow_old = True; i += 1
        else: files.append(argv[i]); i += 1
    if not files: print(__doc__); return 2
    problems = []; runs = {}          # header (part=/subpart= removed) -> state of that profile run
    for fn in files:
        cur = None; nh = 0
        for line in open(fn):
            if line.startswith('#'):
                nh += 1
                key = re.sub(r' part=\S+| subpart=\S+', '', line.strip())
                cur = runs.setdefault(key, dict(T=set(), whole=set(), nsub={}, subs={}, found=[], nodes=0, secs=0.0, endnone=False))
                m = re.search(r' tasks=(\d+)', line)
                if m: cur['T'].add(int(m.group(1)))
                else: problems.append(f'{fn}: header without tasks=')
                m = re.search(r' leafskip=(\d)', line)
                if m and m.group(1) != '0': problems.append(f'{fn}: --leafskip run (leaves not tested)')
                if not m and not allow_old: problems.append(f'{fn}: header has no leafskip= field (older build; use --allow-old-header after checking the command line)')
                if part is not None and f' part={part[0]}/{part[1]} ' not in line.strip() + ' ': problems.append(f'{fn}: header is not for part={part[0]}/{part[1]}')
                continue
            if cur is None:
                if line.strip(): problems.append(f'{fn}: lines before the first header')
                continue
            if 'FOUND' in line: cur['found'].append(f'{fn}: {line.strip()}')
            m = re.match(r'task (\d+)/(\d+) done nodes (\d+) colnodes \d+ time ([\d.]+) result (\S+)', line)
            if m:
                cur['nodes'] += int(m.group(3)); cur['secs'] += float(m.group(4)); cur['T'].add(int(m.group(2)))
                if m.group(5) == 'none': cur['whole'].add(int(m.group(1)))
                continue
            m = re.match(r'sub (\d+):(\d+) done nodes (\d+) time ([\d.]+) result (\S+)', line)
            if m:
                cur['nodes'] += int(m.group(3)); cur['secs'] += float(m.group(4))
                if m.group(5) == 'none': cur['subs'].setdefault(int(m.group(1)), set()).add(int(m.group(2)))
                continue
            m = re.match(r'end profile \d+ tasks (\d+) tasks_run \d+ result (\S+)', line)
            if m:
                cur['T'].add(int(m.group(1)))
                if m.group(2) == 'none': cur['endnone'] = True
                continue
            m = re.match(r'nsub (\d+) (\d+) ', line)
            if m:
                t, S = int(m.group(1)), int(m.group(2))
                if cur['nsub'].get(t, S) != S: problems.append(f'inconsistent subtask count for task {t}')
                cur['nsub'][t] = S
        if nh == 0: problems.append(f'{fn}: no header (empty or not a pack log)')
    if not runs: problems.append('no header found')
    allok = not problems
    label = '' if part is None else f'part {part[0]}/{part[1]}: '
    for key, r in sorted(runs.items()):
        print('run:', key)
        if len(r['T']) != 1: problems.append(f'task counts disagree or missing: {sorted(r["T"])}'); allok = False
        T = min(r['T']) if r['T'] else 0
        if T < 1 and not r['endnone']:      # no task lines: only the run's own end line (pack_v3 >= this version) decides
            problems.append("T = 0 and no 'end profile ... result none' line: decide this profile from the run's RESULT line"); allok = False
        done = set(r['whole']) | {t for t, S in r['nsub'].items() if all(s in r['subs'].get(t, ()) for s in range(S))}
        want = [t for t in range(T) if part is None or t % part[1] == part[0]]
        missing = [t for t in want if t not in done]
        print(f'  {label}tasks complete: {len(want) - len(missing)}/{len(want)} (T={T}); nodes {r["nodes"]:.3e}; cpu time {r["secs"]:.0f}s')
        if missing: print(f'  missing {len(missing)}, first {missing[:10]}'); allok = False
        if r['found']: print('  FOUND:', *r['found'], sep='\n    '); allok = False
    if len(runs) > 1: print(f'NOTE: {len(runs)} distinct runs (profiles or options); each must be complete on its own')
    for p in problems: print('REFUSED:', p)
    tag = 'PART-COMPLETE' if part is not None else 'COMPLETE'
    print(f'{tag}: exhaustive, no partition in ' + ('this part' if part else 'these profiles') if allok else ('PART-' if part else '') + 'INCOMPLETE')
    return 0 if allok else 1

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
