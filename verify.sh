#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname "$0")"
root=$PWD
sha256sum --strict --quiet -c SHA256SUMS
case "${1:---native}" in --quick|--native) ;; *) echo 'use --quick or --native' >&2;exit 2;; esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp Proofs/*.lean Proofs/lean-toolchain "$tmp/"
cd "$tmp"
python3 --version
python3 -I -S -B "$root/demo.py"
python3 -I -S -B "$root/compare.py" "$root"
python3 -I -S -B "$root/sentinel.py"
python3 -I -S -B "$root/fixtures_fixed.py"
if [[ ${1:-} == --quick ]];then echo "PASS Python only";exit 0;fi
unset LEAN_SRC_PATH
export LEAN_PATH=$PWD LEAN_NUM_THREADS=2
lean --version
leanc --version
mods=(ProfileXVI MachineXVI LoopsXVI LimitsXVI ArenaXVII RefineXVII BytesXVII RegionsXVII RequestsXVII ObserveXVII Boundary Observations RefinementOrder Residue Sentinel Exact)
objects=()
for m in "${mods[@]}" InputXVII;do
  lean -DwarningAsError=true -o "$m.olean" -c "$m.c" "$m.lean"
  leanc -O2 -c "$m.c" -o "$m.o"
  objects+=("$m.o")
done
lean -DwarningAsError=true CheckAudit.lean
leanchecker --verbose "${mods[@]}" |tee replay.log
for m in "${mods[@]}";do grep -Fxq "replaying $m" replay.log;done
for m in CombinedXVII PairAudit Mutations FixtureCheck SentinelCheck;do
  case $m in
    CombinedXVII) input=in.txt; ref=expected.txt;;
    PairAudit) input=/dev/null; ref=expected-pairs.txt;;
    Mutations) input=/dev/null; ref=expected-mutations.txt;;
    FixtureCheck) input=/dev/null; ref=expected-fixtures.txt;;
    SentinelCheck) input=/dev/null; ref=expected-sentinel.txt;;
  esac
  lean -DwarningAsError=true --run "$m.lean" < "$input" > interpreted
  lean -DwarningAsError=true -c "$m.c" "$m.lean"
  leanc -O2 -o driver "${objects[@]}" "$m.c"
  ./driver < "$input" > native
  cmp "$ref" interpreted
  cmp interpreted native
  echo "$m Python / interpreter / native agree on $(wc -l < native) rows"
  sha256sum "$ref"
done
echo PASS
