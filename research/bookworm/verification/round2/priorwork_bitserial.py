"""Round 2, lens "earlier work": does the regular-language remark of Section 7 really stop at a
fixed base?

The note says (Section 7): the remark "does not cover a base that is part of the input, where
the alphabet grows with n", and (Section 2) "what it adds in general is that the base may be
part of the input".

Claim tested here: write every column as a block of L = bitlength(n) letters, least significant
bit first; the t-th letter of a block holds bit t of n and, for each of the three cells, bit t
of the written digit or the mark "blank of level j".  The alphabet has 2 * (2 + k)^3 * 4
letters (with the block-start and block-end marks): it depends on k only, not on n.  On this
word

  * "the digit of a blank is < n" is checked by a finite automaton (comparison, low bit first),
  * "a + b + c = s + n c'" is checked by a finite automaton whose only memory is c, c' and a
    bit-level carry d in {-2, ..., 2},

so "the filling is valid" is a regular property of the word annotated with the bits of the
blanks, with a number of states that does not depend on n.  A filling of the level-j blanks is
a set of positions (the 1-bits), so the quantifiers EXISTS / EXISTS! are quantifiers over sets
of positions and the theorem of Buchi, Elgot and Trakhtenbrot applies to the level-k problem
WITH THE BASE IN THE INPUT.  For every fixed k this gives a linear-time algorithm in the
input length m log n (with a constant that is a tower in k, like the note's C_k).

This script makes the claim concrete: ONE transition table, shared by all bases (the memo
below is global and its keys never contain n), is run on instances with bases 2..40 and
compared with the definition (brute force, bases 2..5) and with the project's Section 4
algorithm (bases 6..40).  A first run (output kept in priorwork_bitserial_output_run1_partial.txt)
compared levels 1 and 2 with brute force on bases 2..9, 1-3 columns: 5,000 instances, 0 mismatches.  The construction is the note's own tower of capped counters, put
on top of the bit-level automaton instead of the column-level one.

usage: python3 priorwork_bitserial.py
"""
import os, sys, random, time, itertools

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
sys.path.insert(0, ROOT)
from bookworm.restoration import make, D, B, brute_force, decide

CAP = 2


def encode(inst):
    """word over an alphabet that does not depend on the base"""
    base, cols, top = inst
    L = base.bit_length()
    word = []
    for col in [tuple(c) for c in cols] + [(("d", 0), ("d", 0), top)]:
        for t in range(L):
            cells = tuple(((c[1] >> t) & 1) if c[0] == "d" else ("b", c[1]) for c in col)
            word.append((t == 0, t == L - 1, (base >> t) & 1, cells))
    return word


# ---- the bit-level automaton.  state: (carry into the block, guessed carry out c', bit carry d,
#      lt flags for the three cells) ; between blocks: ("gap", carry)
def base_step(state, letter, bits, guess):
    """bits: the three cell bits (blank bits already chosen).  guess: c' (used at a block start).
    Returns the next state or None."""
    first, last, nbit, cells = letter
    if first:
        assert state[0] == "gap"
        c, cp, d, lt = state[1], guess, state[1], (False, False, False)
    else:
        _, c, cp, d, lt = state
    val = bits[0] + bits[1] - bits[2] - cp * nbit + d
    if val % 2:
        return None
    d = val // 2
    lt = tuple((True if x < nbit else False if x > nbit else f) if cells[r] not in (0, 1) else f
               for r, (x, f) in enumerate(zip(bits, lt)))
    if last:
        if d != 0:
            return None
        if any(cells[r] not in (0, 1) and not lt[r] for r in range(3)):
            return None                      # a blank digit must be < n
        return ("gap", cp)
    return ("in", c, cp, d, lt)


MEMO = {}          # global: shared by all bases


def choices(letter, level):
    """choices made at this letter by level `level`: bits of its blank cells, and for level 1
    also the guess c' at a block start (it is determined by the digits, so it does not change
    any count)."""
    first, last, nbit, cells = letter
    rows = [r for r in range(3) if cells[r] == ("b", level)]
    opts = [dict(zip(rows, v)) for v in itertools.product((0, 1), repeat=len(rows))]
    if level == 1 and first:
        return [(o, g) for o in opts for g in (0, 1)]
    return [(o, None) for o in opts]


def step(level, state, letter, fixed):
    """tower step.  fixed: tuple of (row, bit) for blank cells of higher level."""
    key = (level, state, letter, fixed)
    if key in MEMO:
        return MEMO[key]
    first, last, nbit, cells = letter
    if level == 1:
        new = {}
        for o, g in choices(letter, 1):
            d = dict(fixed)
            d.update(o)
            bits = tuple(cells[r] if cells[r] in (0, 1) else d[r] for r in range(3))
            for q, cnt in state:
                nq = base_step(q, letter, bits, g)
                if nq is not None:
                    new[nq] = min(CAP, new.get(nq, 0) + cnt)
        res = frozenset(new.items())
    else:
        new = {}
        for o, _ in choices(letter, level):
            d2 = dict(fixed)
            d2.update(o)
            f2 = tuple(sorted(d2.items()))
            for q, cnt in state:
                nq = step(level - 1, q, letter, f2)
                new[nq] = min(CAP, new.get(nq, 0) + cnt)
        res = frozenset(new.items())
    MEMO[key] = res
    return res


def initial(level):
    return frozenset({(("gap", 0), 1)}) if level == 1 else frozenset({(initial(level - 1), 1)})


def accepting(level, state):
    if level == 1:
        return sum(cnt for q, cnt in state if q == ("gap", 0)) == 1
    tot = 0
    for q, cnt in state:
        if accepting(level - 1, q):
            tot = min(CAP, tot + cnt)
    return tot == 1


def decide_bits(inst, k):
    word = encode(inst)
    if k == 1:
        st = initial(1)
        for letter in word:
            st = step(1, st, letter, ())
        return any(q == ("gap", 0) for q, _ in st)
    reach = {initial(k - 1)}
    for letter in word:
        nxt = set()
        for o, _ in choices(letter, k):
            f = tuple(sorted(o.items()))
            for st in reach:
                nxt.add(step(k - 1, st, letter, f))
        reach = nxt
    return any(accepting(k - 1, st) for st in reach)


def random_instance(rng, base, m, k):
    def cell():
        return D(rng.randrange(base)) if rng.random() < 0.45 else B(rng.randint(1, k))
    cols = [(cell(), cell(), cell()) for _ in range(m)]
    r = rng.random()
    top = D(0) if r < 0.4 else D(1) if r < 0.8 else B(rng.randint(1, k))
    return make(base, cols, top)


def main():
    rng = random.Random(20261124)
    t0 = time.time()
    print("one bit-level transition table for all bases, against the definition (brute force):")
    for k in (1, 2, 3):
        tot = yes = bad = 0
        for _ in range(1500):
            base = rng.randint(2, 5)
            m = rng.randint(1, 2)
            inst = random_instance(rng, base, m, k)
            want = brute_force(inst, k)
            got = decide_bits(inst, k)
            tot += 1
            yes += want
            if got != want:
                bad += 1
                if bad <= 3:
                    print("   MISMATCH", k, inst, want, got)
        print("  level %d: %d instances, bases 2..5, 1-2 columns (%d yes): %d mismatches   [%.0fs, table entries so far: %d]"
              % (k, tot, yes, bad, time.time() - t0, len(MEMO)), flush=True)
    print("the same table, against the project's Section 4 algorithm (bases 6..40):")
    for k in (1, 2, 3):
        tot = yes = bad = 0
        for _ in range(1500 if k < 3 else 300):
            base = rng.randint(6, 40) if k < 3 else rng.randint(6, 12)
            m = rng.randint(1, 4 if k < 3 else 2)
            inst = random_instance(rng, base, m, k)
            want = decide(inst, k)
            got = decide_bits(inst, k)
            tot += 1
            yes += want
            if got != want:
                bad += 1
                if bad <= 3:
                    print("   MISMATCH", k, inst, want, got)
        print("  level %d: %d instances, bases %s (%d yes): %d mismatches   [%.0fs, table entries so far: %d]"
              % (k, tot, "6..40" if k < 3 else "6..12", yes, bad, time.time() - t0, len(MEMO)), flush=True)
    letters = {key[2] for key in MEMO}
    print("distinct letters seen: %d (the alphabet for k = 3 has at most 2*2*2*5^3 = 1000 letters, whatever the base)"
          % len(letters))
    print("keys of the table contain no base: (level, state, letter, bits of higher-level blanks)")


if __name__ == "__main__":
    main()
