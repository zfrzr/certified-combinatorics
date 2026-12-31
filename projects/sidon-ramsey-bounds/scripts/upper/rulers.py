"""rulers.py SETS OUT: the Golomb rulers of the sets in a list of cat_lists.cpp, one byte a mark, for open_keys.cpp and open_rulers.cpp."""
import sys

sets = open(sys.argv[1], "rb").read()
K = sets[4]
rulers = {bytes(x - s[2] for x in s[2:2 + K]) for s in (sets[i:i + 32] for i in range(32, len(sets), 32))}
open(sys.argv[2], "wb").write(b"".join(sorted(rulers)))
print(len(rulers), "rulers with", K, "marks")
