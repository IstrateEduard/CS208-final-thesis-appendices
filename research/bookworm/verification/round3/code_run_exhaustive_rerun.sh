#!/bin/sh
# Round 3 / code lens, check 2: re-run after change (1) to restoration.solve (k == 1 branch).
# All level-1 families of the first run, and a sample of the others.
cd "$(dirname "$0")"
OUT=code_logs/code_exhaustive_rerun.log
: > $OUT
for b in 2 3 4 5 6 7 8 9; do python3 code_test_exhaustive.py $b 1 1 >> $OUT 2>&1; done
for b in 2 3 4 5; do python3 code_test_exhaustive.py $b 2 1 >> $OUT 2>&1; done
python3 code_test_exhaustive.py 2 3 1 >> $OUT 2>&1
python3 code_test_exhaustive.py 3 3 1 3 >> $OUT 2>&1
# sample of the families with k >= 2
python3 code_test_exhaustive.py 2 1 4 >> $OUT 2>&1
python3 code_test_exhaustive.py 9 1 3 >> $OUT 2>&1
python3 code_test_exhaustive.py 2 2 2 >> $OUT 2>&1
python3 code_test_exhaustive.py 2 2 3 >> $OUT 2>&1
python3 code_test_exhaustive.py 3 2 2 >> $OUT 2>&1
python3 code_test_exhaustive.py 4 2 2 >> $OUT 2>&1
echo DONE >> $OUT
