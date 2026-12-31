#!/bin/bash
# Checked singular-value intervals and perturbation guarantees for the revised full experiment.
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
root=$PWD
out=$(realpath -m "$1/spectral")
mkdir -p "$out"
sha256sum --quiet -c SHA256SUMS
bash Spectral/regenerate.sh >"$out/generate.log"
cd Spectral
source ../scripts/mathenv.sh
export LEAN_PATH="$LEAN_PATH:$root/Analysis:$root/Proofs/.lake/build/lib/lean:$root/Extension"
export LEAN_NUM_THREADS=1
source ../scripts/spectral-plan.sh
test "${#all[@]}" = "$(find . -maxdepth 1 -name '*.lean'|wc -l)"
for m in "${all[@]}";do
  echo "building $m"
  lean -j1 -s262144 -o "$m.olean" "$m.lean" >>"$out/build.log" 2>&1 || { tail -20 "$out/build.log";exit 1; }
done
bash ../spectral-client.sh "$out"
replay=(lean -j1 -s262144 --run ../ReplayOrdered.lean)
parallel=(lean "-j${REPLAY_JOBS:-1}" -s262144 --run ../ReplayGroups.lean)
"${replay[@]}" +VIEndpoints +SampleFast +IsingRankStability "${A[@]}" VIGram0 VIGram1 VIGram2 >"$out/a.replay" 2>&1
"${parallel[@]}" +VIGram VIGram{3..7} >"$out/b.replay" 2>&1
"${parallel[@]}" +VIProofRA +VIProofRB +VIProofRC +VIEntries VIBy{0..6} >"$out/by.replay" 2>&1
"${replay[@]}" +VIBy{0..6} +VIMarginBridge +VIGram{0..7} VIByCase VICheck{0..6} VIPlusVectors VIFloor >"$out/vectors.replay" 2>&1
"${replay[@]}" +VIFloor "${S[@]}" >"$out/sharp.replay" 2>&1
"${replay[@]}" +VIBoth "${T[@]}" >"$out/top.replay" 2>&1
lean -j1 -s262144 --run ../scripts/Deps.lean "${all[@]}" >"$out/closure.log"
lean -j1 -s262144 --run ../scripts/Trace.lean "${all[@]}" >"$out/theorems.tsv"
for f in a b by vectors sharp top;do grep 'REPLAY OK' "$out/$f.replay";done
cat "$out/closure.log"
