# Level-k "bookworm" addition puzzles are solvable in polynomial time, for every fixed k

Draft v0.4, 25 November 2026.

**Status.** Algorithms and proofs written by an AI assistant (Claude); "I" in this note is
that assistant. Both algorithms were compared with the definition on all instances of several
small families and on large random samples (Section 9). Three rounds of review and a final
check of the last changes, all by AI agents (seven adversarial referees and a literature
check), found no error in the proofs and no wrong answer of a program; their corrections are
worked into this version (Section 10). The few corrections made after the final check were
tested but not reviewed again. **Not yet checked by a human expert.** On 9 December 2026 the
correctness of the algorithm of Section 4 (Lemmas 1 to 3 and Section 4.4, every k) and the true
answers on the examples of Section 6, with the answers of the two printed level-2 algorithms as
read here, were machine-checked in Lean
(`lean/TilesProof/Bookworm.lean`, `BookwormExamples.lean`), and so were the reduction of
subtraction to addition of Section 4.5 and the fact that carries as in Section 1 exist exactly
when the numbers add up (`BookwormSubtraction.lean`), and Lemma 4 (in the form
"a step depends on the digits only through x(u)"), Lemma 5 (also for infinite lo and hi), and Lemma 6
for the behaviours as maps on states, with at most 385 pieces (`BookwormDigitFree.lean`), and
the remark on the size of the numbers and the correctness of the algorithm of Section 5.5
(`BookwormPieces.lean`, where Lean's kernel also runs it on instances in base 10^18), and, for
a fixed base, the regularity remark of Section 7 (`BookwormRegular.lean`), and the extension
of Section 8 to "exactly c" (`BookwormExactly.lean`), and that the referee's merging of dead
states in Section 8 changes no answer (`BookwormMerge.lean`), and the extension to restricted
cells (`BookwormRestricted.lean`) and to more addends (`BookwormAddends.lean`). Of the running
times only the counting behind the bound of Theorem A0 was checked (`BookwormCost.lean`: a
step reads only the digits above its level, the tables and the bound per column).

This note answers Open Question 3 of

> B. Chapman, L. Chung, E. D. Demaine, Y. Irino, D. Hendrickson, T. Kamata, R. Uehara.
> *A Bookworm Climbs up the Polynomial Hierarchy: Meta-Restoration Complexity in Arithmetic
> Puzzles.* FUN 2026, LIPIcs vol. 366, article 12.

which reads:

> "While we have shown that level-2 additive restorations admit a polynomial-time algorithm,
> the computational complexity of level-k additive or subtractive restorations for k > 2
> remains open. Do such problems climb higher in the polynomial hierarchy, or can they still
> be solved efficiently?"

Answer: for every fixed k they can still be solved efficiently. The multiplication version,
by the same paper, is complete for the k-th level of the polynomial hierarchy.

## 1. The problem

Definitions are those of the paper (Sections 2.1 and 4.1), with one harmless generalisation
noted below.

An **instance** is a written addition in base n >= 2 of two m-digit numbers and their sum.
It has m columns, numbered 1 (least significant) to m. Column i has three cells: a_i and b_i
(the digits of the two addends) and s_i (the digit of the sum). The sum may have one more
digit, the **top cell** t; if it does not, t is the written digit 0. Each cell is either a
written digit or a **blank of level j** for some j in {1, ..., k}. A level may have no blank
at all, and one column may contain blanks of different levels.

(In the paper the top cell is always a written 0 or 1. Here it may be any cell. The paper's
instances are a special case.)

Add a boundary column m+1 with cells (0, 0, t) (the paper's column C_{m+1}). A **filling**
assigns a digit in {0, ..., n-1} to every blank. It is **valid** if there are carries
c_0, c_1, ..., c_{m+1} with

    c_0 = 0,     a_i + b_i + c_{i-1} = s_i + n * c_i   for i = 1, ..., m+1,     c_{m+1} = 0.

Since a_i + b_i + c_{i-1} <= 2n - 1, each carry is 0 or 1 and is determined by the digits
(c_i is the quotient of a_i + b_i + c_{i-1} by n). For the boundary column the equation says
t = c_m.

Write v_j for the list of all blanks of level j. "EXISTS! x : P(x)" means that exactly one
x satisfies P. The **level-k problem** (Definition 5 of the paper) asks whether

    EXISTS v_k   EXISTS! v_{k-1}   EXISTS! v_{k-2}  ...  EXISTS! v_1 :   the filling is valid.

Level 1 asks whether the puzzle can be completed. "EXISTS! v_1" alone asks whether a puzzle
has a unique solution. Level 2 asks whether the level-2 blanks can be filled so that the
remaining puzzle has a unique solution, and so on.

The input has about 3m digits of log n bits each. "Polynomial time" should therefore mean
polynomial in m and log n. The paper states O(nm) for its level-1 algorithm and "polynomial
time", with O(n) per column test, for level 2. Of the earlier texts (Section 7), the thesis
of one of its authors states O(m log n) and the report of three of them linear time in m.

## 2. Results

**Theorem A (main result).** For every fixed k >= 1, the level-k problem for additive
restorations is decidable with O(D_k * m) arithmetic operations on integers of O(log n) bits,
where D_k depends only on k. So it is in P for every fixed k, also when the base is large and
written in binary. When the answer is yes, a suitable filling of the level-k blanks is
returned (for k = 1: a valid filling of the puzzle). The same holds for subtractive
restorations as defined in Section 4.5.

**Theorem A0 (the simpler algorithm).** The same problem is decidable in time
O(C_k * n^3 * m) by an algorithm that tries all digits for every blank.

Theorem A0 is proved first (Section 4) because it contains the idea; Theorem A (Section 5)
removes the dependence on n by replacing "try all digits" with arithmetic on intervals.

**What is new and what is not.**

* New, as far as the literature check of Section 10 could tell: an explicit answer to Open
  Question 3, namely two algorithms with proofs and bounds for every fixed k; and the
  observation of Section 6 that the two level-2 algorithms found in print (FUN 2026,
  Section 6.2; Irino's thesis, proof of Theorem 4.2), read literally, give wrong answers on
  explicit small instances.
* Not new: level 1. Deciding an additive restoration, constructing a solution and counting
  the solutions in time linear in m is in a 2024 technical report by three of the paper's
  authors and, with the bound O(m log n) and the counting recurrence written out, in Irino's
  2025 thesis (Section 7). Counting gives the uniqueness test. (An exact count can have
  about 2m log n bits, so "O(m log n)" for counting is meant with unit-cost arithmetic; the
  uniqueness test only needs counts capped at 2.)
* Level 2 in polynomial time is *claimed* in the thesis (as O(m log n)) and in the paper (as
  polynomial time). I believe the claim is true: it is Theorem A with k = 2, in the paper's
  model. But it needs a different algorithm from the printed ones.
* **In hindsight the answer is not surprising.** That the problem is in P for every fixed k
  follows from a classical theorem on finite automata: directly when the base is fixed, and
  also when the base is part of the input, by writing the columns bit by bit (Section 7; the
  second part was pointed out by a reviewer). What this note adds is explicit algorithms,
  an explicit bound for the algorithm of Section 4 (72 n^3 m for k = 2), a treatment of
  large bases with at most 469 pieces per column, programs, and tests.

Three limits.

* C_k and D_k grow extremely fast with k (Section 8). The result says that no level of the
  polynomial hierarchy is climbed when k is fixed; it says nothing useful when k is part of
  the input.
* From level 4 on the programs can be slow: when every column has a blank of the top
  level, the number of states they keep grows into the thousands and beyond (Section 8).
  The program of Section 4 is in addition limited by its factor n^3.
* The proofs are elementary but have many small cases, and no human has checked them.

## 3. The idea

Columns influence each other only through the carry, which is 0 or 1. So "how many ways
are there to fill the level-1 blanks" can be computed column by column, keeping two numbers:
the number of ways that end with carry 0 and with carry 1. To decide "exactly one" these
numbers never need to be known beyond "0, 1, or at least 2". That gives a machine with at
most 9 states that reads the columns one at a time.

"Exactly one filling of the level-2 blanks makes that machine accept" is then a question of
the same kind about the first machine: keep, for each of its 9 states, the number of
level-2 fillings so far that lead to it, again capped at 2. That is a second machine. Repeat
k-1 times. For the outermost "EXISTS" simply collect the set of states that can be reached.

## 4. The algorithm that tries all digits (Theorem A0)

### 4.1 Capped counting

For a natural number x let cap(x) = min(2, x). For all natural numbers x, y:

    cap(x + y) = cap(cap(x) + cap(y)),        cap(x * y) = cap(cap(x) * cap(y)).        (1)

(If x or y is at least 2 then both sides are 2, unless the other one is 0 in the product, in
which case both sides are 0; if both are below 2, cap changes nothing.) By induction the
first identity holds for sums of any number of terms: the cap of a sum is the cap of the sum
of the capped terms. And x = 1 iff cap(x) = 1. Section 4 uses only sums; Section 5 also uses
products.

### 4.2 The machines

A **local filling** of column i at level j assigns digits to the level-j blanks of column i.
Fix a column i and digits for all of its cells. For carries c, c' in {0, 1} say that the
column **allows** (c, c') if a_i + b_i + c = s_i + n * c'. (For the boundary column this
forces c' = 0, since 0 + 0 + c <= 1 < n.)

Define finite sets Q_1, Q_2, ... by

    Q_1 = {0, 1, 2} x {0, 1, 2},        Q_j = the set of all functions from Q_{j-1} to {0, 1, 2}.

So |Q_1| = 9 and |Q_j| = 3^|Q_{j-1}|. Each Q_j has an initial element and a set of accepting
elements:

    init_1 = (1, 0);                    init_j = the function that is 1 on init_{j-1} and 0 elsewhere;
    Acc_1 = { (q_0, q_1) : q_0 = 1 };   Acc_j = { g : cap( sum of g(q) over q in Acc_{j-1} ) = 1 }.

**Step functions.** Let i be a column and u digits for all cells of column i of level
greater than j (written digits count as given). For j = 1 and q = (q_0, q_1) in Q_1 define
step_1(q, i, u) = (q'_0, q'_1) with

    q'_c' = cap( sum of q_c over all local fillings w of column i at level 1
                           and all c in {0,1} such that column i with digits (u, w) allows (c, c') ).

For j >= 2 and g in Q_j define step_j(g, i, u) = g' with

    g'(q') = cap( sum of g(q) over all local fillings w of column i at level j
                           and all q in Q_{j-1} with step_{j-1}(q, i, (u, w)) = q' ).

**Runs.** Let U be digits for all blanks of level greater than j in columns 1..i, and U_h
its part in column h. Put

    run_j(U, 0) = init_j,        run_j(U, h) = step_j( run_j(U, h-1), h, U_h )   for h = 1, ..., i.

So run_j(U, i) depends only on the digits in columns 1..i, and it makes sense for a filling
that is only defined on those columns.

### 4.3 What the machines compute

**Lemma 1 (level 1).** Let U assign digits to all blanks of level >= 2 in columns 1..i. For
c in {0, 1}, component c of run_1(U, i) equals cap(N), where N is the number of fillings W
of the level-1 blanks in columns 1..i for which there are carries c_0 = 0, c_1, ..., c_i = c
such that every column h <= i, with digits (U, W), allows (c_{h-1}, c_h).

*Proof.* Induction on i. For i = 0 there is one (empty) filling and the carry is 0, which is
init_1 = (1, 0). For the step, a filling of columns 1..i is a filling W' of columns 1..i-1
together with a local filling w of column i; the blanks are different cells, so every pair
(W', w) is a filling. The carries are determined by the digits, so each filling is counted
for exactly one carry sequence. Hence the number of fillings ending with carry c' is the sum,
over w and over c such that column i with (U_i, w) allows (c, c'), of the number of fillings
W' ending with carry c. By (1) the cap of this sum is the cap of the same sum of capped
numbers, which is the definition of step_1. ∎

**Lemma 2 (level j >= 2).** Let U assign digits to all blanks of level > j in columns 1..i.
For every q in Q_{j-1},

    run_j(U, i)(q) = cap( number of fillings W of the level-j blanks in columns 1..i
                               with run_{j-1}((U, W), i) = q ).

*Proof.* Induction on i. For i = 0 the only filling is empty and run_{j-1}(., 0) = init_{j-1}.
For the step, write a filling of columns 1..i as (W', w) as before. By definition of runs,
run_{j-1}((U, W', w), i) = step_{j-1}( run_{j-1}((U, W'), i-1), i, (U_i, w) ); the right-hand
side depends on W' only through the state q = run_{j-1}((U, W'), i-1). Hence the number of
fillings (W', w) that lead to q' is the sum, over w and over q with
step_{j-1}(q, i, (U_i, w)) = q', of the number of W' that lead to q. Apply (1) and the
induction hypothesis. ∎

For digits U of all blanks of level > j let S_j(U) be the statement
"EXISTS! v_j ... EXISTS! v_1 : the filling is valid" (with the levels above j filled by U).

**Lemma 3.** For every j >= 1 and every U:  run_j(U, m+1) is in Acc_j  if and only if  S_j(U).

*Proof.* Induction on j. For j = 1: by Lemma 1 with i = m+1 and c = 0, component 0 of
run_1(U, m+1) is cap of the number of valid fillings of the level-1 blanks (a filling is
valid iff the carries exist with c_{m+1} = 0), and this is 1 iff there is exactly one.
For j >= 2: the sets { W : run_{j-1}((U, W), m+1) = q } for different q are disjoint, so by
Lemma 2 and (1),

    cap( sum over q in Acc_{j-1} of run_j(U, m+1)(q) )
        = cap( number of fillings W of the level-j blanks with run_{j-1}((U, W), m+1) in Acc_{j-1} )
        = cap( number of W with S_{j-1}(U, W) )            (induction hypothesis),

and this is 1 iff exactly one W satisfies S_{j-1}(U, W), which is S_j(U). ∎

### 4.4 The outermost quantifier

**Algorithm for level k >= 2.** Compute sets R_0, R_1, ..., R_{m+1} of elements of Q_{k-1}:

    R_0 = { init_{k-1} },
    R_i = { step_{k-1}(g, i, u) : g in R_{i-1}, u a local filling of column i at level k }.

Answer yes iff R_{m+1} contains an element of Acc_{k-1}.

**Algorithm for level 1.** Compute run_1(., m+1) with all blanks at level 1 and answer yes
iff its component 0 is not 0. (To test for a unique solution answer yes iff it is 1.)

**Proof of correctness.** A filling V of the level-k blanks is a choice of one local filling
per column, and the choices in different columns are independent. By induction on i,
R_i = { run_{k-1}(V, i) : V a filling of the level-k blanks in columns 1..i }. So R_{m+1}
meets Acc_{k-1} iff some V has run_{k-1}(V, m+1) in Acc_{k-1}, iff (Lemma 3) some V
satisfies S_{k-1}(V), which is the level-k statement. For level 1 use Lemma 1 directly. ∎

**A filling as output.** Keep, for every element of R_i, one filling of the level-k blanks
of columns 1..i that leads to it. If R_{m+1} contains an accepting element, its stored
filling V satisfies S_{k-1}(V). (For k = 1 keep one valid partial filling per carry instead.)

**Running time.** Evaluate the step functions with a table, so that each value
step_j(g, i, u) is computed once. For a fixed column i and level j there are at most
|Q_j| * n^(number of cells of column i of level > j) arguments, and one evaluation runs over
at most n^(number of level-j cells of column i) local fillings and at most |Q_{j-1}| states.
A column has 3 cells, so the work per column is at most
k * |Q_{k-1}| * |Q_{k-2}| * n^3 table operations (with |Q_0| read as 2), each on objects of
size at most |Q_{k-2}|. The sets R_i have at most |Q_{k-1}| elements, and testing membership
in Acc_{k-1} costs an amount that depends on k only. Summing over the m+1 columns gives
O(C_k n^3 m) with C_k = k * |Q_{k-1}| * |Q_{k-2}|^2: C_2 = 72 and C_3 = 3 * 19683 * 81,
about 4.8 million. This proves Theorem A0. ∎

### 4.5 Subtraction

A subtractive restoration is a written subtraction x - y = z of m-digit numbers with borrows.
It is correct exactly when the addition y + z = x is correct (the borrows of the subtraction
are the carries of the addition). So relabelling the rows turns a level-k subtractive
instance into a level-k additive instance with the same blanks and the same valid fillings.
The paper treats subtraction "analogously" without spelling out a definition; this is the
natural one, and the paper uses the same row swap for cryptarithms in its Section 5.1.

## 5. Large bases: the algorithm that never tries digits (Theorem A)

Notation in this section: x, e, d, lo, hi and t are integers; "pieces" are intervals of
integers. Two letters change their meaning here: from Section 5.2 on, b is a value of a
behaviour (in 5.1 it is still a digit), and in Lemma 5 and its proof t is an integer, not the
top cell.

### 5.1 A column depends on its digits through one number

For a column with digits a, b, s put

    e = a + b - s.

The column allows (c, c') iff a + b + c = s + n c', i.e. iff e = n c' - c. For
(c, c') = (0,0), (1,0), (0,1), (1,1) the right-hand side is 0, -1, n, n-1: four different
numbers, because n >= 2. So a column with all digits given allows **at most one** pair, and
which one depends only on e. Write chi(e) for that pair, and chi(e) = none if e is not one of
the four numbers. (The boundary column needs no special treatment: there a = b = 0, so
e = -t lies between -(n-1) and 0, and only the pairs (0,0) and (1,0) can occur.)

The cells of the addends enter e with sign +1, the cell of the sum with sign -1. For a local
filling w of some blanks of the column, let d(w) be the signed sum of its digits. If the
blanks filled by w are r+ cells of the addends (r+ <= 2) and r- cells of the sum (r- <= 1),
put

    r = (r+) + (r-),      dmin = -(n-1) (r-),      dmax = (n-1) (r+).                     (2)

### 5.2 Behaviours

Fix a column. For every integer x define, level by level:

    beta_0(x) = chi(x);
    beta_1(x) = the function that sends each pair P in {0,1}^2 to
                    cap( number of local fillings w at level 1 with chi(x + d(w)) = P );
    beta_j(x) = the function that sends each value b of beta_{j-1} to
                    cap( number of local fillings w at level j with beta_{j-1}(x + d(w)) = b )     (j >= 2).

Here x stands for the contribution to e of everything except the blanks of levels <= j.
If the column has no blank of level j, the only local filling is empty and d = 0. (Which
values b occur depends on the column; only the values with beta_j(x)(b) > 0 matter below.)

Each behaviour acts on the states of Section 4. For q in Q_1 and g in Q_j (j >= 2):

    T_1(beta)(q) = (q'_0, q'_1),   q'_c' = cap( sum over c of beta((c, c')) * q_c );
    T_j(beta)(g) = g',             g'(q') = cap( sum over values b of beta(b) *
                                                 ( sum of g(q) over q with T_{j-1}(b)(q) = q' ) ).

**Lemma 4.** Let u be digits for all cells of column i of level > j, and let x(u) be the
signed sum of the written digits of the column and of the digits u. Then for every state g
of level j:   step_j(g, i, u) = T_j( beta_j(x(u)) )(g).

*Proof.* Induction on j. For j = 1: with digits (u, w) the column has e = x(u) + d(w) and
allows exactly the pair chi(e), if any. So the sum defining step_1 is, for each c', the sum
over c of q_c times the number of w with chi(x(u) + d(w)) = (c, c'). By (1), sums and
products, its cap is the cap of the sum of q_c times the capped numbers, which is
T_1(beta_1(x(u)))(q). For j >= 2: by induction step_{j-1}(q, i, (u, w)) =
T_{j-1}(beta_{j-1}(x(u) + d(w)))(q), because x(u, w) = x(u) + d(w). Group the local fillings
w by the value b = beta_{j-1}(x(u) + d(w)). The sum defining step_j becomes the sum over b of
(number of w with value b) times (sum of g(q) over q with T_{j-1}(b)(q) = q'). Apply (1). ∎

**Corollary.** Let x_i be the signed sum of the written digits of column i. In the algorithm
of Section 4.4,

    R_i = { T_{k-1}(b)(g) : g in R_{i-1},  b a value of beta_{k-1} on the set
                                             { x_i + d(w) : w a local filling at level k } },

and for level 1, run_1(., i) = T_1(beta_1(x_i))( run_1(., i-1) ).

So everything is determined by the functions beta_j of each column. The point of this section
is that they can be written down without going through the digits.

### 5.3 Counting fillings that land in an interval

**Lemma 5.** Let w range over the fillings of r blank cells of one column as in (2), let
lo <= hi be integers (lo = -infinity and hi = +infinity are allowed) and x an integer. Let
hits(x) be the number of w with lo <= x + d(w) <= hi. Then

    cap(hits(x)) = 0     if x < lo - dmax or x > hi - dmin;
    cap(hits(x)) = 1     if x = lo - dmax or x = hi - dmin;
    and for lo - dmax < x < hi - dmin:
    cap(hits(x)) = 2     if r >= 2, or if r = 1 and lo < hi;
    cap(hits(x)) = 1     if r = 0, or if r = 1 and lo = hi.

*Proof.* Let f(t) be the number of w with d(w) = t. Four facts.
(i) f(t) >= 1 exactly for dmin <= t <= dmax: the smallest value dmin is reached with addend
digits 0 and sum digit n-1, the largest dmax with addend digits n-1 and sum digit 0, and
raising one addend digit or lowering the sum digit by one changes d by one.
(ii) f(dmin) = f(dmax) = 1: the fillings just described are the only ones with these values.
(iii) If r >= 2 then f(t) >= 2 for dmin < t < dmax. Take a filling w with d(w) = t and two of
its cells. If both are addend cells with digits (y, y'), then (y+1, y'-1) or (y-1, y'+1) is
another filling with the same d, unless y = y' = 0 or y = y' = n-1. If one is an addend cell
with digit y and the other the sum cell with digit z, then (y+1, z+1) or (y-1, z-1) is
another one, unless (y, z) = (n-1, 0) or (0, n-1). So if w is the only filling with its
value, every pair of its cells is in one of these extreme positions; for r = 2 and for r = 3
this forces w to be the filling of value dmin or the one of value dmax.
(iv) If r = 1 then f(t) = 1 for dmin <= t <= dmax; if r = 0 the only value is 0 = dmin = dmax.

Now hits(x) is the sum of f(t) over the integers t with lo - x <= t <= hi - x. By (i) the sum
is 0 unless this range meets [dmin, dmax], i.e. unless lo - dmax <= x <= hi - dmin. If
x = lo - dmax the only t in both is dmax, so hits(x) = 1 by (ii); likewise for x = hi - dmin
with t = dmin. Let lo - dmax < x < hi - dmin. Then the common part is the non-empty interval
[t_1, t_2] with t_1 = max(lo - x, dmin) and t_2 = min(hi - x, dmax), where lo - x < dmax and
hi - x > dmin. If r = 0 it is {0} and hits(x) = 1. If r = 1, hits(x) = t_2 - t_1 + 1 by
(iv), and t_1 = t_2 is only possible when lo - x = hi - x, i.e. lo = hi (the alternatives
lo - x = dmax, hi - x = dmin, dmin = dmax are excluded). If r >= 2 then
dmax - dmin >= 2(n-1) >= 2; if [t_1, t_2] contains some t with dmin < t < dmax then
hits(x) >= 2 by (iii); otherwise [t_1, t_2] is {dmin} or {dmax}, which would need
hi - x = dmin or lo - x = dmax, both excluded. ∎

### 5.4 Behaviours are constant on a few intervals

Say that a function on the integers has **at most M pieces** if the integers can be cut
into at most M intervals on each of which it is constant.

**Lemma 6.** For every column and every j, beta_j has at most 469 pieces. Given the pieces of
beta_{j-1} (their end points and values), the pieces of beta_j can be computed with a number
of additions and comparisons of integers that is bounded by an absolute constant, plus
tests whether two values of beta_{j-1} are equal.

*Proof.* beta_0 = chi has at most 7 pieces: the four single numbers -1, 0, n-1, n and the
three stretches around them. Let beta_{j-1} have pieces I_1, ..., I_M with values
b_1, ..., b_M, where I_p = [lo_p, hi_p], and let r, dmin, dmax be as in (2) for the level-j
blanks of the column. For a value b,

    beta_j(x)(b) = cap( sum of hits_p(x) over the pieces p with b_p = b )
                 = cap( sum of cap(hits_p(x)) over these p ),

where hits_p(x) is the number of local fillings w with x + d(w) in I_p. (For j = 1 the pieces
with value "none" are left out.) By Lemma 5, cap(hits_p(x)) is constant on each of the five
stretches  x < lo_p - dmax,  x = lo_p - dmax,  lo_p - dmax < x < hi_p - dmin,
x = hi_p - dmin,  x > hi_p - dmin. So beta_j is constant on every interval that contains
none of the numbers lo_p - dmax, lo_p - dmax + 1, hi_p - dmin, hi_p - dmin + 1 except
possibly as its first element. There are at most 4M such numbers, hence at most 4M + 1
pieces, and the value on each piece is obtained by evaluating the formula of Lemma 5 at one
of its points.

If the column has no blank of level j then beta_j(x) is "1 on beta_{j-1}(x) and 0
elsewhere", which has exactly the pieces of beta_{j-1}. A column has three cells, so at most
three levels have a blank in it. Starting from 7 and applying M -> 4M + 1 at most three
times gives at most 469. ∎

The bound 469 is far from what happens. The largest number of pieces found for any column is
9, 13, 17, 21, 25, 27 for bases 2 to 7 and 29 for every base from 8 on that was tried (up to
10^30 by a reviewer); it is reached by a column with blanks of three different levels.

**Size of the numbers.** Every beta_j is constant on x <= -2n and on x >= 2n. To see this,
let [Dmin_j, Dmax_j] be the range of the signed sum of all blanks of levels 1 to j of the
column (Dmin_0 = Dmax_0 = 0, and going from j-1 to j adds the dmin and the dmax of the
level-j blanks). By induction on j, beta_j is constant on the set of x with
x + Dmax_j <= -2, and on the set of x with x + Dmin_j >= n + 1. For j = 0 this says that
chi(x) = none for x <= -2 and for x >= n + 1. For the step, let x + Dmax_j <= -2 and let w be
a local filling at level j. Then x' = x + d(w) satisfies x' + Dmax_{j-1} <= x + Dmax_j <= -2,
because d(w) is at most the dmax of level j. So beta_{j-1}(x') is the constant value of
beta_{j-1} on its set, the same for all such x and w; hence beta_j(x) depends only on the
number of local fillings, not on x. (For j = 1 the constant value is "none", which is not
counted, and beta_1(x) is the function that is 0 everywhere.) The other side is the same
with Dmin. Since a column has at most two addend cells and one sum cell,
-(n-1) <= Dmin_j and Dmax_j <= 2(n-1), so the two sets contain all x <= -2n and all
x >= 2n. Consequently, if neighbouring pieces with equal values are merged (the program does
this), all end points of pieces lie between -2n and 2n, and the numbers lo_p - dmax, ...,
hi_p - dmin + 1 formed from merged pieces in the proof of Lemma 6 lie between -4n and 4n.

### 5.5 The algorithm and its running time

For each column i:

1. compute x_i (the signed sum of its written digits) and the pieces of beta_{k-1} by
   Lemma 6, merging neighbouring pieces with equal values after each level (for k = 1: the
   value beta_1(x_i));
2. the level-k fillings w of the column take every value d(w) in [dmin, dmax] (fact (i)), so
   the values b needed in the Corollary are those of the pieces of beta_{k-1} that meet
   [x_i + dmin, x_i + dmax];
3. compute R_i from R_{i-1} and these values b by the Corollary.

Answer yes iff R_{m+1} meets Acc_{k-1} (for k = 1: iff component 0 of the final state is
not 0). By Lemma 4 and its Corollary these are the same sets R_i as in Section 4.4, so the
answer is correct.

*Returning a filling.* For k >= 2 remember, for each element of R_i, the element of R_{i-1}
and the piece it came from; at the end go back through the columns, pick in each one a
number in the piece and in [x_i + dmin, x_i + dmax], and choose digits with that signed sum
minus x_i. (The program chooses these digits already when it forms the element, which comes
to the same.) For k = 1 remember one predecessor per carry: if beta_1(x_i) is positive on the
pair (c, c') and carry c is reachable, then some filling of the column has signed sum
n c' - c - x_i, and digits with that sum are chosen.

*Running time.* Step 1 takes at most k applications of Lemma 6 per column, each a bounded
number of additions and comparisons of integers of absolute value at most 4n (by the remark
after Lemma 6), plus equality tests between behaviours, whose cost depends on k only. Steps 2 and 3 handle at most 469
values b and at most |Q_{k-1}| states, and evaluating T_{k-1} costs an amount that depends on
k only. So the whole algorithm uses O(D_k m) operations on integers of O(log n) bits, where
D_k collects these costs and depends only on k. This proves Theorem A. ∎

For k = 1 and for the uniqueness test this is O(m) operations, the same order as in the
earlier work on level 1.

## 6. The level-2 algorithms that have been printed

Everything in this section is about algorithms as they are printed, read literally. I
believe that the results they are meant to prove are true, at least in the paper's model
(Section 6.3).

### 6.1 The paper (FUN 2026, Section 6.2)

The paper builds a graph with vertices v_{i,b} (column i, carry b) and adds

> "an edge v_{i-1,b} -> v_{i,b'} if there exists an assignment to the type-2 entries of column
> C_i such that there exists a unique way to fill in the type-1 entries of column C_i"

consistent with carry-in b and carry-out b'. It then decides the level-2 problem "by checking
whether this graph contains a valid path" from carry 0 on the left to carry 0 on the right,
and concludes that "reachability in this graph determines whether a globally consistent and
unique assignment exists". The paper does not define "valid path"; I read it as "path". This
is the reading most favourable to the paper among those tried: the round-1 referee tested
five readings of the text, and none gives a correct algorithm (Section 10).

So the printed algorithm tests whether some carry sequence exists along which every column
has exactly one level-1 filling. That condition is necessary for a yes-answer (if the puzzle
obtained from some filling of the level-2 blanks has a unique solution, then in each column
the level-1 filling that fits the carries of that solution is the only one that fits them,
since a second one could be swapped in). It is not sufficient, for two reasons.

*Other carry sequences with more fillings.* Base 10, no level-2 blank:

      1 0 _
    + 1 0 _
    -------
      2 _ 0

The units column can be 0 + 0 (carry 0, tens digit 0) or any of the nine pairs with sum 10
(carry 1, tens digit 1). So the puzzle has 10 solutions and the correct answer is "no". In
the printed algorithm the units column has an edge for carries (0, 0), because 0 + 0 is the
only filling with those carries; the other columns have edges for (0, 0) too; a path exists;
the answer is "yes". The same happens with a level-2 blank present: in `10A + 10_ = 2__`
(A a level-2 blank, `_` level-1 blanks) every choice of A leaves 10 solutions, and the
printed algorithm answers "yes" (take A = 9 and carries 0).

*Several carry sequences that are each unique.* Base 2: `11 + 1_ = 1__` has two solutions,
11 + 10 = 101 and 11 + 11 = 110, along two different carry sequences, and every edge on both
is "unique". (A similar example was found by the round-1 referee.)

The single-column test of the paper (its Lemma 17) is correct; the round-1 referee checked it
against enumeration. What fails is the step from columns to the whole puzzle.

### 6.2 An earlier algorithm by one of the authors (Irino's thesis, 2025, proof of Theorem 4.2)

The thesis is not cited in the paper; that its algorithm is an earlier form of the paper's is
my inference from the shared author and the shared structure. The thesis labels every edge
of a column without level-2 blanks with the number of fillings of the column; it then sets
to 0 both edges that leave a vertex when both are non-zero, and sets to 0 every edge with
label 2 or more; it labels the edges of columns with a level-2 blank by the test that the
paper also uses; and it asks for a path with all labels 1.

Three remarks on the comparison. The thesis forbids leading zeros; the examples below have
written leading digits, so that rule plays no role in them. Its informal description lets a
level-2 blank be turned into a level-1 blank as well as into a digit, while its formal
definition uses digits only; this changes no answer (if turning some cells into level-1
blanks leaves a unique solution, writing that solution's digits into them leaves the same
single solution). And the program used here for the columns with a level-2 blank implements
the *statement* of the thesis's Lemma 4.4, not the tables in its proof, which a reviewer
found to contain at least one wrong entry; so the comparison is, if anything, favourable to
the thesis.

The thesis algorithm answers the first example of Section 6.1 correctly. But:

* **Wrong "yes".** `10A + 10_ = 2__` has no good filling of A, and the thesis algorithm
  answers "yes". This does not depend on how the pruning rule is read. The thesis argues only
  that a path implies a unique solution; this example refutes that direction.
* **Wrong "no".** `1A_ + 10_ = 250` in base 10: only A = 5 leaves a unique solution, namely
  150 + 100 = 250, so the answer is "yes". In the thesis algorithm the tens column accepts carry-in 0 (with A = 5)
  and carry-in 1 (with A = 4), so both edges that leave the start of the units column lead
  on, and the pruning rule removes both; the answer is "no". A reviewer checked that this
  holds under each of three readings of the pruning rule. (Under the literal reading the
  simpler `10_ + 10_ = 200`, which has the unique solution 100 + 100 = 200, is also answered
  "no".)

### 6.3 How often, and what remains true

On the level-2 instances of Section 9 that lie inside the paper's model (top cell a written
0 or 1), four sets contain instances with more than one column: all 8,192 base-2 instances with two columns,
all 31,250 base-3 instances with two columns, 14,186 random instances and 14,424 erased
additions. On these the algorithm printed in the paper answers "yes" wrongly 106, 306, 159
and 302 times (1.0 to 2.1 percent) and never answers "no" wrongly. The thesis algorithm errs
in both directions: 18 wrong "yes" and 795 wrong "no"; 54 and 1,248; 46 and 493; 89 and 510.
On the five families with a single column (1,746 instances) the paper's algorithm makes no
error and the thesis algorithm answers "no" wrongly 30 times.

The thesis numbers are for my transcription of its algorithm (literal reading), run in the
paper's model, which includes instances that the thesis's own rules exclude. A reviewer
repeated the count in the thesis's own model, on legal instances only: 27 wrong "yes" and 99
wrong "no" among the 4,032 instances in base 2 with two columns, 39 and 516 among 18,000 in
base 3 with two columns, and 2,484 and 12,393 among 258,048 in base 2 with three columns.

The paper's Lemma 13 states that determining whether a puzzle "admits a unique solution" is
in P; the argument printed for it is the reachability test for the *existence* of a
solution. The counting argument that is needed is in the earlier thesis, and the result is
stated in the earlier report (Section 7), so this is a gap in the printed proof and not a
missing result.

I believe the statements themselves hold in the paper's model: level 1 with counting (the
earlier work), and level 2 in polynomial time, even with O(m) arithmetic operations (Theorem
A with k = 2, which no human has checked). For the thesis's own model, which forbids leading
zeros, the algorithm of Section 4 extends to restricted cells (Section 8; stated there
without a written proof and tested only by a referee's implementation). That would give
polynomial time in n and m, but not the bound O(m log n) that the thesis states. No longer
version of the paper was found. The thesis and the report are in Japanese and were read from
their extracted text by AI only; the reading of the pruning rule (page 23 of the thesis)
should be confirmed by someone who reads Japanese.

## 7. Earlier work, and why the result is not surprising in hindsight

* **Level 1, by three of the paper's authors.** Y. Irino, T. Kamata, R. Uehara, IPSJ SIG
  Technical Report 2024-AL-199(6), Theorem 2.4 and Corollary 2.5: an additive restoration
  with two addends can be decided, a solution constructed and the solutions counted in time
  linear in m, by dynamic programming over the carry. Y. Irino's master's thesis (JAIST,
  March 2025), Theorems 3.4 and 3.5: the same in O(m log n) for addition and subtraction,
  with the counting recurrence written out (its Section 3.1.4); Theorem 3.9: O(k^3 m log n)
  for k addends. The thesis (Section 5.3) asks whether the complexities of "triple,
  quadruple, ..." puzzles form a hierarchy; the FUN paper answers this for multiplication and
  leaves addition open.
* **Regular languages.** For fixed k, "the filling is valid" is checked by a two-state carry
  automaton, and each quantifier EXISTS or EXISTS! over a filling is a quantifier over sets
  of positions of a word. By Büchi's theorem (also due to Elgot and to Trakhtenbrot) such
  properties define regular languages, which are decidable in linear time. With one letter
  per column this needs a fixed base. A reviewer pointed out that it also covers a base that
  is part of the input: write every column bit by bit, with the bits of n repeated in every
  column and a mark at the end of each column; the alphabet then does not depend on n,
  "digit below n" and the column equation can be checked bit by bit with bounded memory, and
  the same theorem gives a linear-time algorithm in m log n for every fixed k. The reviewer
  checked this by program with one transition table for all bases, without a mismatch: with
  the final version of that program, 4,500 instances with bases 2 to 5 at levels 1 to 3
  against the definition and 3,300 instances with bases 6 to 40 (level 3 only up to base 12)
  against the program of Section 4; and in an earlier run, which then stopped with an error
  in the reviewer's own level-3 code, 5,000 instances with bases 2 to 9 at levels 1 and 2
  against the definition. It has had no human check. The capped counters of Section 4 are the standard way
  to make such an argument explicit: counting runs in a finite semiring keeps a language
  regular (Droste and Gastin 2007, Lemma 6.1 in the authors' preprint). So membership in P
  for fixed k could have been predicted. The classical theorem is effective, so it also
  yields an algorithm and a bound; what it does not give without further work is the concrete
  machines of Section 4, the bounds for k = 2 and 3, or the treatment of large bases by
  intervals.
* **Uniqueness quantifiers elsewhere.** The case k = 2 of the paper's level-k SAT theorem
  follows from the completeness of EXISTS EXISTS! 3SAT for the second level of the polynomial
  hierarchy, which the compendium of Schaefer and Umans (entry L21) attributes to Marx
  (published 2008); the paper proves its theorem without this reference. "Add clues to make
  the solution unique" problems were studied as the fewest clues problem by Demaine, Ma,
  Schvartzman, Waingarten and Aaronson; the thesis (its Section 5.3) already suggests that
  the double restoration can be seen as such a problem.

## 8. How big the machines are, extensions, open questions

|Q_1| = 9, |Q_2| = 3^9 = 19,683, |Q_3| = 3^19683. The constants C_k of Theorem A0 are
therefore harmless for k = 2 and k = 3 and useless as numbers from k = 4 on; D_k of
Theorem A contains the same state counts and, in addition, the factor from Lemma 6.

In practice only the states that actually occur are built, and how many occur depends
strongly on the instance.

* On the random instances of Section 9 the sets R_i stay small: at most 35 elements, and on
  the dense huge-base instances with at most 12 columns (Part 5 of `fast_crosscheck.py`) at
  most 36, 153 and 79 at levels 3, 4 and 5. These are the maxima of one sample; a referee's
  larger sample of the same kind gave 37, 313 and 944.
* When every column has a blank of the top level, the sets grow with the number of columns
  from level 4 on. This was found by a round-3 referee and is reproduced by
  `bookworm/experiments/state_growth.py`: erased additions in base 10 and in base 10^18 in
  which every column has one level-k blank and each other cell is a blank of a random level
  with probability 1/2, three instances per size. At level 2 the largest set has 6 elements
  and at level 3 at most 54, for up to 4,000 columns. At level 4 it has 30 to 230 elements
  for 125 columns and 2,190 to 4,329 for 4,000 columns, and the time per column grows about
  tenfold over that range (the slowest instance with 4,000 columns took about 10 s in base 10
  and about 14 s in base 10^18). At level 5 it reached 34,562 elements for 250 columns in
  base 10 and 158,949 for 500 columns in base 10^18 (slowest instances: about 35 s and about
  150 s; larger sizes were not run). The referee measured
  7,237 and 13,008 elements on two level-4 instances with 16,000 columns, the second with a
  memory peak of 2.2 GB.

So from level 4 on the number of states can make the programs slow, at least when every
column has a blank of the top level; for such instances the linear bound of Theorem A is of
theoretical interest. (With blanks of random levels and up to 200 columns the sets stayed
small in the referee's runs: at most 55 and 152 elements at levels 4 and 5.) Whether the sets
level off for longer instances is not known.

A remedy that a referee tried, but that is not in the project's programs: merge states that
can no longer lead to "exactly one". When the level-1 machine is used under a higher level
(k >= 2), a state in which no counter equals 1 can never become accepting: every term of the
sums that define the next state is a multiple of a counter, so counters from {0, 2} only
produce 0 or numbers of at least 2. The four such states can be made one, so that Q_1 has 6
states instead of 9, and the higher machines shrink with it. The round-4 referee gave the
argument that no answer changes at any level k >= 2 (now machine-checked in Lean,
`lean/TilesProof/BookwormMerge.lean`) and tried it in a patched copy of the
solver: no wrong answer on 175,345 instances compared with the definition (levels 2 to 5),
and on the family above the largest set fell from 54 to 6 at level 3 and from 625-1,772 to
54 at level 4 (1,000 columns, six instances), and from 1,692-5,951 to 143-482 at level 5
(125 columns, three instances). Report and program: `research/bookworm/verification/round4/`.

Extensions of the algorithm of Section 4 (the referee tested them on 21,000 instances with
its own implementation; they are not part of the experiments of Section 9):

* **More addends.** With N addends the carry lies in {0, ..., N-1}; Q_1 becomes
  {0,1,2}^N, n^3 becomes n^(N+1), and enough boundary columns must be added to absorb the
  last carry. Polynomial for fixed N and k. (The correctness is machine-checked in
  `lean/TilesProof/BookwormAddends.lean`, not the running time.)
* **Restricted cells.** If some blanks may only take digits from a given set (for example
  "no leading zero"), let the local fillings range over the allowed digits. (Machine-checked
  in `lean/TilesProof/BookwormRestricted.lean`.)
* **"Exactly two", or another fixed number, instead of "exactly one"** (the paper's Open
  Question 1 mentions "exactly two"): cap the counters one above that number and accept when
  the count equals it. Identity (1) holds for every cap. (Machine-checked in
  `lean/TilesProof/BookwormExactly.lean`.)

Open:

* k as part of the input. The problem is then in PSPACE (evaluate the quantifiers one after
  the other; at most 3m + 1 levels are non-empty); whether it is easier is not known to me.
* Whether Section 5 extends to the three extensions above. For "exactly two" the same proof
  should work with more cases in Lemma 5; this has not been written.
* The quantifier "exactly half of all x", also from the paper's Open Question 1, needs
  unbounded counters and is not covered.

## 9. Computer checks

Code: `bookworm/restoration.py` (`brute_force`: the definition evaluated literally; `solve`:
Section 4; `printed_level2`: the paper's Section 6.2 as printed; `thesis_level2`: the thesis
algorithm, literal reading) and `bookworm/fast.py` (`solve_fast`: Section 5). Both solvers
refuse malformed input (a base below 2, a written digit that is not a digit of the base, a
blank of a level above k, a cell of the wrong shape) with an error. Outputs:
`evidence/bookworm/`.

| Check | Script and output | Result |
|---|---|---|
| Hand-checkable puzzles at levels 1 to 3, the five examples of Section 6 and one of the round-1 referee's, with the definition, both algorithms and both published algorithms; five malformed inputs must be refused | `bookworm/tests/smoke.py`, `smoke.txt` | pass |
| The two lemmas behind Section 5 against direct enumeration of digits: Lemma 5 for bases 2 to 6 and all shapes of blank cells; the behaviours beta_1 to beta_4 of every pattern of cells for bases 2 to 9, taken from the function that the solver itself uses and compared with the definition computed with the test's own signs; the contribution of the written digits | `bookworm/tests/fast_unit.py`, `fast_unit.txt` | 208,680 and 160,000 cases, all equal; pieces per column at most 9, 13, 17, 21, 25, 27, 29, 29 for bases 2 to 9; 3,480 columns for the written digits |
| **Every** instance of these families: base 2 with one column (levels 1 to 4) and two columns (levels 1 to 3); base 3 with one column (levels 1 to 3) and two columns (levels 1 and 2); bases 4 and 5 with one column (levels 1 to 3); base 8 with one column and written digits 0, 1, 7 (levels 1 to 3). Top cell: written 0, written 1, or a blank. Both algorithms against the definition; every filling returned with a yes-answer is checked (it must give a digit of the base to exactly the level-k blanks, and satisfy the definition) | `bookworm/experiments/exhaustive_small.py`, `exhaustive_small.txt` | 184,820 instances, 0 mismatches for either algorithm; 208,116 returned fillings, all correct |
| Random instances with random cells, 1 to 4 columns, levels 1 to 4; base drawn uniformly from 2 to 10 and the instance redrawn if it has more than 60,000 fillings, so small bases are more frequent. Both algorithms against the definition; every filling returned for a yes-answer (by either algorithm) checked against the definition; and, when the top cell is a written 0 or 1 (levels 2 to 4), a brute force and a dynamic programme coded separately by another AI agent (same idea as Section 4, different code) | `bookworm/experiments/crosscheck.py 20000 1`, `crosscheck.txt` | 65,000 instances (27,719 yes), 0 mismatches; 55,438 returned fillings, all correct; separate programs agree on all 31,970 compared |
| The same on correct additions with erased cells (a valid filling always exists) | `bookworm/experiments/crosscheck.py 20000 7 planted`, `crosscheck_planted.txt` | 65,000 instances (54,710 yes), 0 mismatches; 109,420 returned fillings, all correct; separate programs agree on all 32,467 compared |
| The algorithm of Section 5 with a second generator: against the definition (Part 2, bases 2 to 10); against the algorithm of Section 4 on bases 11 to 60, which are too large for brute force (Part 3; here the returned fillings are checked with the Section 4 algorithm, at level 1 with the rules) | `bookworm/experiments/fast_crosscheck.py 10000 3`, `fast_crosscheck.txt` | Part 2: 32,500 instances, 0 mismatches, 20,610 fillings correct. Part 3: 4,900 instances, 0 mismatches, 2,461 fillings accepted |
| Huge bases with many blanks of all levels (bases from 61 up to above 2^1100, up to 12 columns, levels 1 to 5, written digits often at the ends of the digit range): the algorithm of Section 5 against an implementation of Section 5 written separately by a reviewer from the text of the note. Same answer required, and each program's filling must be accepted by the other | same script, Part 5 | 8,500 instances, 0 disagreements, no filling rejected |
| Huge bases (10^9, 10^18, 10^30, 2^1100 + 1) with 100 and 2,000 columns and few blanks, levels 2 and 3: timing, the returned filling checked with the same code, and two uniqueness tests whose answers are known by construction | same script, Part 4 | under 0.1 s per instance; known answers correct. A timing and consistency check only |
| The two published level-2 algorithms, on the level-2 instances whose top cell is a written 0 or 1 | `exhaustive_small.py` and `crosscheck.py` in both modes | see Section 6.3 |
| Growth of the Section 4 algorithm with the number of columns: erased base-10 additions with 50 to 1,600 columns at level 2 and 25 to 400 at level 3, base 4 with 10 to 80 columns at level 4 | `bookworm/experiments/scaling.py`, `scaling.txt` | time proportional to the number of columns (under 1 s for 1,600 columns at level 2, in Python); the set of states kept never exceeded 16. These instances have few blanks of the top level; see the next row |
| Size of the sets R_i when every column has a blank of the top level: erased additions in base 10 and base 10^18, three instances per size, algorithm of Section 5; 125 to 4,000 columns at levels 2 to 4, and at level 5 up to 250 columns (base 10) or 500 columns (base 10^18) | `bookworm/experiments/state_growth.py`, `state_growth.txt` | level 2: 6 elements; level 3: at most 54; level 4: up to 4,329 at 4,000 columns (slowest instance about 14 s); level 5: up to 158,949 at 500 columns (slowest instance about 150 s). See Section 8 |
| Planted errors: 22 small changes (one or two lines each) to `bookworm/fast.py` that make it wrong on some instance (a wrong answer or a wrong filling; in one case a crash; 20 designed by the round-3 referee, 2 by the author), each applied to a scratch copy and run against the three scripts of rows 1 to 3; also two changes that alter no answer, and the unchanged program | `bookworm/experiments/planted_errors.py`, `planted_errors.txt` | every one of the 22 is noticed by at least one script: `fast_unit.py` notices 20 (not the two changes in step 2 of the algorithm, which the unit test does not call), `exhaustive_small.py` 20 (not two dropped cut points of Lemma 6), `smoke.py` 15. The unchanged program passes. Before rows 2 and 3 were extended on the referee's advice, three of these changes passed both `smoke.py` and the whole exhaustive run |

What the checks do not cover. For large bases with more than a few blanks no program that
follows the definition can run. A program that tries all digits was run up to base 60 in
these scripts and up to base 80 by a referee; beyond that the comparison is between programs
that implement the same Section 5, written by different AI agents. (With at most three
blanks the round-2 audit compared with the definition for bases up to 300.) Levels
above 5 are not in these scripts; a referee ran 14,000 instances at levels 6 and 7. The
extensions of Section 8 are not in these scripts. The safeguard for Section 5 is the unit
test of the two lemmas (row 2) together with the random comparisons (rows 4 to 7); the
exhaustive run alone would miss some faults (last row).

## 10. Independent review

All reviewers are AI agents (Claude) that were instructed to look for errors. Their reports
and their own programs are in `research/bookworm/verification/`.

**Round 1 (version 0.1: Sections 1 to 4 and the claim about the paper's printed algorithm).**

| Reviewer | Scope | Outcome |
|---|---|---|
| adversarial referee (`referee_report.md`) | fidelity to the paper, every step of Section 4, the claim about the printed algorithm, own implementation written before reading the project's code, evidence audit | "Correct with minor fixes." No error in Section 4. Own implementation agrees with the definition on 2,809,618 exhaustively enumerated instances and 139,000 random ones (levels up to 6), and with the project's code on 29,000. Lemmas 1 to 3 tested as stated on 4.36 million individual statements. Five readings of the printed level-2 algorithm tried; none is correct. One major point (earlier work by the paper's authors was not cited) and twelve minor ones |
| literature check (`../novelty_check.md`) | has the question been answered; has the flaw been noticed; what should be cited | No answer to Open Question 3 and no erratum found (DataCite, DROPS, OpenAlex, Semantic Scholar, arXiv, the authors' publication lists, JCDCG^3 2026, IPSJ, JAIST, CiNii). Found the 2024 report and the 2025 thesis, and the references of Section 7 |

**Round 2 (version 0.2: the new Section 5, the statements about earlier work, the evidence).**

| Reviewer | Scope | Outcome |
|---|---|---|
| Section 5 referee (`round2/section5_report.md`) | every step of Section 5; own implementation written from the text before reading `bookworm/fast.py` | "Correct with minor fixes." Lemmas 4, 5, 6 and the Corollary proved as written. With its own program, no mismatch in: Lemma 5 against enumeration (1.17 million cases) and against an exact count for bases up to 2^521 - 1 (2.56 million); behaviours against their definition (367,500); the whole algorithm against the definition (180,526 exhaustive and 72,000 random instances, 146,490 fillings); against the round-1 referee's Section 4 program for bases 13 to 80 (7,253); against `solve_fast` on huge bases (66,000). Found a false sentence about the experiments (21 pieces; the true maximum is 29), a crash of the code for bases from 2^1024 on, quadratic bookkeeping in the code, and no filling returned at level 1 |
| earlier-work referee (`round2/priorwork_report.md`) | Sections 2, 6, 7 and the references, against the paper, the thesis and the report (Japanese read from extracted text); own transcription of the thesis algorithm | "Correct with fixes." Quotations verbatim; all examples right; the project's transcription of the thesis algorithm agrees with an independent one on 564,108 instances. Two major corrections of text: the classical theorem on regular languages also covers a base that is part of the input (Section 7), and the example for the thesis algorithm's wrong "no" should not depend on the reading of its pruning rule (Section 6.2). Several attributions made more precise |
| audit (`round2/audit_report.md`) | every number against the evidence files; all experiments rerun; the round-1 issues; planted-error test; own instance families | "Correct with minor fixes." All numbers matched and all runs reproduced. 96,730 own instances from seven families the project's generators do not produce (bases up to 300, levels up to 6) agree for both algorithms. Six planted errors all caught. Found two wrong statements about the experiments and several inexact descriptions |

Version 0.3 took up these points: the code of `bookworm/fast.py` was rewritten (integers
only, back-pointers, fillings at level 1), the experiments were extended and rerun, and
Sections 2, 5.4, 5.5, 6, 7, 8 and 9 were corrected. Round 3 found that a few of the 47 points
had been corrected only in part; version 0.4 corrects them, except that some letters still
have two meanings (see below).

**Round 3 (version 0.3: the rewritten code, the corrected text, the numbers).** The first
run of this round was cut off by a usage limit before the referees had written their
reports. The programs and outputs it left showed one defect, which was fixed before the
second run: the level-1 branch of `solve` in `bookworm/restoration.py` still copied the
growing filling at every column (232 s for 80,000 columns; about 1.5 s after the fix). The
table describes the second run.

| Reviewer | Scope | Outcome |
|---|---|---|
| code referee (`round3/code_report.md`) | `bookworm/fast.py` and `solve` read against Section 5, statement by statement; own tests and those begun in the first run; running time and memory | "Correct, with minor fixes to the text." No error in either program. No disagreement on 3,060,065 exhaustively enumerated instances (45 families; 1,285,125 of them run again after the fix above), on 152,000 random instances in five kinds of test (against the definition; against a digit-trying program for bases 11 to 80; against the round-2 referee's implementation for bases up to above 2^2000) or on 14,000 instances at levels 6 and 7; every filling returned was accepted by a checker that is not `bookworm/fast.py`. The paragraph on the size of the numbers holds for the program (the largest number it forms is 2n + 1). Findings: with a blank of the top level in every column the sets R_i grow into the thousands at level 4 and the tens of thousands at level 5 (Section 8); malformed input was not refused; the cache of `bookworm/fast.py` is keyed by whole columns, which wastes memory |
| text referee (`round3/text_report.md`) | all 47 points of round 2 against version 0.3; every new or rewritten statement against the paper, the thesis, the report and the reference records; every number against the evidence files; the README and the AI log of the project | "Correct with minor fixes." No error in any theorem or proof; the new paragraph on the size of the numbers is correct (the induction was to be written out). All numbers equal their sources; all examples and the counts of Section 6.3 reproduced. 20 minor or wording points. The main one: the planted-error test was described too favourably. Of 20 planted changes of the referee's own, three faults in the code for Lemma 6 passed both the smoke test and the whole exhaustive run, which then had two columns only for base 2 |

Version 0.4 takes up these points.

* Programs. Malformed input is refused. The exhaustive run has a new family (base 3 with two
  columns) and checks every returned filling. The unit test takes the behaviours from the
  solver's own function and uses its own signs. The planted-error test is a script with a
  saved output (`planted_errors.py`). The growth of the sets R_i is measured
  (`state_growth.py`). All experiments of Section 9 were run again after the last change.
* The round-3 code referee's own test programs (`code_test_random.py`,
  `code_test_exhaustive.py`, `code_test_level67.py` and `code_static_probe.py` in `round3/`)
  were also run again, by the author, on the final programs. Apart from timings the outputs
  equal the referee's logs line by line: 152,000 random instances, 1,285,125 exhaustively
  enumerated ones and 14,000 at levels 6 and 7, no disagreement. The one difference is
  intended: the last line of the probe expects the old error for a blank above level k, and
  the programs now refuse such input with a different error. Outputs:
  `evidence/bookworm/referee_tests_rerun/`.
* Text. Sections 1, 2, 5.4, 5.5, 6, 7, 8, 9 and this section.
* Not taken up. The cache key in `bookworm/fast.py` (it costs memory, not correctness). Some
  letters still have two meanings; the head of Section 5 now says which.

**Final check of version 0.4 (round 4).** One more referee (`round4/diff_report.md`) reviewed
only what had changed since round 3: the changed passages of this note, the changed and new
scripts, the README and the AI log of the project. Verdict: "Correct with minor fixes. The
changes from version 0.3 to version 0.4 contain no error in mathematics and no wrong
number." The induction of Section 5.4 was found correct in every step; every number in the
changed passages equals its source; the three quick scripts and four of the round-3
referee's tests, run again by this referee, reproduce the saved outputs; all 22 planted
changes do make the program wrong. The referee listed four minor points and fifteen of
wording: a sentence of the Status paragraph that said more than the reviews had found; the
sentence of Section 6.3 on restricted cells; two gaps in the programs' checks (a cell of the
wrong shape was not refused, and the test scripts did not check that the digits of a
returned filling are digits of the base, although all 208,116 fillings of the exhaustive run
turned out to be in range); and wording. The referee also tried the remedy of Section 8.

These points are taken up in the present text and programs: cells of the wrong shape are
refused, the test scripts check the cells and the range of every returned filling, and all
experiments of Section 9 and the round-3 referee's test programs were then run once more,
with the same results. These last corrections were tested but not reviewed.

**Still open after review.** No human expert has read the proofs. The corrections made after
the final check were tested but not reviewed again. The authors have not been asked whether they know the
answer or the flaws. DBLP and Google Scholar could not be searched. The Japanese texts were
read by AI only, from extracted text. The remark that the classical theorem covers a base in
the input is a reviewer's argument, checked by program for levels 1 to 3 only. For large
bases with many blanks the programs can only be compared with each other and with the
referees' implementations of the same Section 5.

## References

Read for this note (copies in `references/papers/`):

* B. Chapman, L. Chung, E. D. Demaine, Y. Irino, D. Hendrickson, T. Kamata, R. Uehara.
  A Bookworm Climbs up the Polynomial Hierarchy: Meta-Restoration Complexity in Arithmetic
  Puzzles. FUN 2026, LIPIcs vol. 366, pages 12:1-12:15, 2026.
  doi:10.4230/LIPIcs.FUN.2026.12.
* Y. Irino. 覆面算・虫食い算の計算複雑性に関する研究 (master's thesis, Japan Advanced
  Institute of Science and Technology, March 2025). http://hdl.handle.net/10119/19825.
  Read from the extracted Japanese text (Chapters 3 to 5).
* Y. Irino, T. Kamata, R. Uehara. 虫食い算と覆面算の計算複雑性について. IPSJ SIG Technical
  Report 2024-AL-199, no. 6, pages 1-8, 2024. https://ipsj.ixsq.nii.ac.jp/records/238533.
  Read from the extracted Japanese text (the statements of Theorem 2.4 and Corollary 2.5).

Records retrieved by the literature check (`research/bookworm/novelty_check.md`); the papers
themselves were not opened by Claude, and by the check only where its report says so. Verify
before external use.

* M. Droste, P. Gastin. Weighted automata and weighted logics. Theoretical Computer Science
  380(1-2):69-86, 2007. doi:10.1016/j.tcs.2007.02.055. (Lemma 6.1 was read in an authors'
  preprint; the numbering in the journal version was not checked.)
* J. R. Büchi. Weak second-order arithmetic and finite automata. Mathematical Logic Quarterly
  6(1-6):66-92, 1960 (the record uses the journal's present name).
  doi:10.1002/malq.19600060105.
* C. C. Elgot. Decision problems of finite automata design and related arithmetics.
  Transactions of the American Mathematical Society 98(1):21-51, 1961.
  doi:10.1090/S0002-9947-1961-0139530-9.
* B. A. Trakhtenbrot (spelled Trahtenbrot in the record). Finite automata and the logic of
  one-place predicates. American Mathematical Society Translations, Series 2, pages 23-55,
  1966. doi:10.1090/trans2/059/02.
* M. Schaefer, C. Umans. Completeness in the Polynomial-Time Hierarchy: A Compendium. Version
  of 5 October 2008, https://ovid.cs.depaul.edu/documents/phcom.pdf (entry L21 read by the
  literature check; journal record not verified).
* D. Marx. Complexity of unique list colorability. Theoretical Computer Science
  401(1-3):62-76, 2008. doi:10.1016/j.tcs.2008.03.018. (Not opened; cited through the
  compendium.)
* E. D. Demaine, F. Ma, A. Schvartzman, E. Waingarten, S. Aaronson. The fewest clues problem.
  Theoretical Computer Science 748:28-39, 2018. doi:10.1016/j.tcs.2018.01.020. (The abstract
  read was that of the FUN 2016 version, doi:10.4230/LIPIcs.FUN.2016.12.)
