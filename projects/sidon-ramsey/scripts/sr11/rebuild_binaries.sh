#!/bin/bash
# rebuild_binaries.sh JOBDIR OUTDIR [ONLY]: builds the solver programs of the [146] run again from the sources in JOBDIR (this folder), one after
# the other, for every processor type that ran counted units, and compares the sha256 with the one that the units recorded (table below).
# The run built with -march=native on each machine; here -march is set to what g++ called that machine. g++ 13.3.0 (Ubuntu 24.04) is the compiler
# of the run; another compiler gives other files. ONLY: a pattern, e.g. src_big5e, to do a part of the table.
set -u; J=$(cd "${1:?}" && pwd); mkdir -p "${2:?}"; O=$(cd "$2" && pwd); ONLY=${3:-.}; g++ --version | head -1; bad=0; n=0
while read -r dir name march want; do
  [[ "$dir $name $march" =~ $ONLY ]] || continue
  (cd "$J/$dir" && sha256sum -c --quiet SHA256.txt) || { echo "the sources in $dir do not agree with SHA256.txt"; exit 1; }
  l=$(sed -n 's/^ *\(g++ .*\)$/\1/p' "$J/$dir/BUILD.txt" | grep -E -- " -o $name [A-Za-z0-9_]+\.cpp$"); [ "$(echo "$l" | wc -l)" = 1 ] && [ -n "$l" ] || { echo "no single build line for $name in $dir"; exit 1; }
  read -ra w <<< "${l/-march=native/-march=$march}"; k=${#w[@]}; out=$O/$name.$march; n=$((n+1))
  (cd "$J/$dir" && "${w[@]:0:k-3}" -o "$out" "${w[k-1]}") || { echo "build failed: $name $march"; bad=$((bad+1)); continue; }
  got=$(sha256sum < "$out" | cut -c1-64); [ "$got" = "$want" ] && r=same || { r="DIFFERENT, the run had $want"; bad=$((bad+1)); }
  echo "$dir $name $march $got $r"
done <<'TABLE'
src pack_192s_big5 znver4 a61e71efb9b34ec0d4c2b188c89f2c160e2d49ea389d2b490ec22edf8d38bf33
src pack_192s_big5 skylake-avx512 feef9978d53f441f2742237f5a9a38c143a096258cb513bc2dd7b7628fb0b1b5
src pack_192s_big5 graniterapids 8df433b024c628ff9d0da94bbb66dfebd165510d05a345cbcc0355a19b9e7657
src pack_192g_big5 znver4 7b32b707ca94ea2eec29115158c8aa23ed32ad79dec5756b1deaa90136e0d1aa
src_big5d pack_192s_big5d znver4 d39a37b68e26a534227421fa1cb065cad63001e4807fb0c0dede5fdf89d186ce
src_big5d pack_192s_big5d skylake-avx512 adfea0ccb62ff2ccf790b9dc6e2c197d43b92aca8876040cfa4e97d43f8669ca
src_big5d pack_192s_big5d sapphirerapids 8aef63dd9afd1936397da3468e2ad8c1da8d439caa4451a57e027738bbbe1eb0
src_big5d pack_192s_big5d graniterapids 9f1d2b5121515f9f17bd7ff878bc6be804ac994aee643e086ddc6e3eacc4c06d
src_big5e pack_192s_big5e znver4 8d9475166fdbbc044a669aee0ecabab1c5d3f2bd4c1f940b6c44601d9b64a076
src_big5e pack_192s_big5e skylake-avx512 95c5a1306253b8868c873600bccaab30cdff2616404886fc53af1b5f3d13d264
src_big5e pack_192s_big5e icelake-server e484dea796c3380154bc1ff14e608992ef687f0b9edc507bc2296c31f0f107da
src_big5e pack_192s_big5e graniterapids 3db72a1b0437f882429e1b77d3fdcfda5b1ca1320debb6be05c8731f331a3266
TABLE
echo "$n programs built, $bad not the same"; [ $bad = 0 ]
