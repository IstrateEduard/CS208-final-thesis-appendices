#!/bin/zsh
# usage: run_one.sh <mutant dir>     prints one line: caught / not caught by each of the three scripts
d=$1; name=$(basename $d)
export PYTHONDONTWRITEBYTECODE=1
verdict() {  # $1 = output file, $2 = exit status, $3 = pattern that must be present for a clean pass
  if [[ $2 -ne 0 ]]; then echo "CAUGHT (stops with $(grep -o '[A-Za-z]*Error' $1 | tail -n 1))";
  elif grep -q "MISMATCH" $1; then echo "CAUGHT ($(grep -c MISMATCH $1) mismatch lines)";
  elif grep -q "$3" $1; then echo "not caught"; else echo "UNCLEAR"; fi
}
cd $d
python3 -B bookworm/tests/fast_unit.py > out_unit.txt 2>&1; u=$(verdict out_unit.txt $? "ALL PASS")
python3 -B bookworm/tests/smoke.py > out_smoke.txt 2>&1; s=$(verdict out_smoke.txt $? "ALL PASS")
python3 -B bookworm/experiments/exhaustive_small.py > out_exh.txt 2>&1; e=$(verdict out_exh.txt $? "total mismatches of the two algorithms of the note: 0")
echo "$name | fast_unit.py: $u | smoke.py: $s | exhaustive_small.py: $e"
