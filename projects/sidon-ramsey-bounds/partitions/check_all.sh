#!/bin/bash
# Checks the nine partitions of the paper from the definition.
set -e; cd "$(dirname "$0")"
for f in n*_k*.txt; do n=${f#n}; n=${n%%_*}; k=${f#*_k}; python3 verify_partition.py "$n" "${k%.txt}" "$f"; done
