# ruler_bin.py OUT IN..: joins text lists of rulers with one number of marks, adds mirror images, writes 16-bit marks (input of mirror.cpp).
import sys
from array import array
S=set()
for f in sys.argv[2:]:
    for l in open(f):
        v=tuple(map(int,l.split()))
        S.add(v);S.add(tuple(v[-1]-x for x in reversed(v)))
open(sys.argv[1],'wb').write(array('H',[x for v in sorted(S) for x in v]).tobytes());print(sys.argv[1],len(S))
