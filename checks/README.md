# Checks

Each module in this folder examines some statements of the paper on **all
posets with a given number of elements**.

"All posets with *n* elements" means all naturally labeled posets on
0, …, *n* − 1 (those in which *i* < *j* in the poset implies *i* < *j* as
integers). Every poset with *n* elements is isomorphic to at least one of
them. There are 1, 2, 7, 40, 357, and 4,824 of them for *n* = 1, …, 6.

## How to run

From the top folder of the repository:

```
python3 -m checks quick                 # every check, n = 2, 3, 4; under a second
python3 -m checks full                  # the runs in the table below; about 10 minutes
python3 -m checks.switch_lemma 5        # one check, for one or several n
python3 -m checks.switch_lemma --help   # what exactly the check examines
```

A check prints one line with the numbers of objects that it examined, or
it stops with an `AssertionError` that names the statement and the
counterexample. The checks are `assert` statements, so Python must not be
run with `-O`; the package refuses to load in that case.

## Which check examines which statement

The numbers are those of the version of the paper dated December 18, 2026.
The docstring of each module gives the details.

| Module | Statements | How |
|---|---|---|
| `switch_lemma` | Lemma 2.2; Theorem 2.5 (a) to (d), which contains Propositions 3.6, 3.7, and 3.8 | Every set *S* of initial marks, every pair of legal rows with *A*(*s*) ≤ *B*(*s*) for all *s* in *S*, and **every** sequence of choices in step 3 of the switch. The paper has one initial mark *x*, which is the case *S* = {*x*}. |
| `reversed_hypothesis` | Remark 2.6: the trial exchange treats the two rows alike; with one initial mark *x* and *A*(*x*) > *B*(*x*), parts (a), (b), and (c) of Theorem 2.5 hold, and part (d) holds with both inequalities reversed | Every pair of legal rows: every set of marks for the trial exchange; every letter *x* with *A*(*x*) > *B*(*x*), and **every** sequence of choices in step 3 of the switch. |
| `proof_steps` | Lemma 3.2(ii); the invariant (3.3) and Proposition 3.5(i), (ii); Lemma 3.3; the formula for the free columns in the proof of Proposition 3.8 | A walk through every reachable set of marks, for all *S* with at most two letters. |
| | Lemma 3.4; the mirror symmetry of the switch | Samples with a fixed seed: 40 and 30 for each poset. |
| `injection` | Theorem 1.3 (the map is well defined and injective; the defect is the number of missed pairs), hence Theorem 1.2; Propositions 4.2, 4.4, 4.5; Theorem 5.1 (a) ⇔ (c) | Every *x*, every *k*, every pair in *E_{k−1}* × *E_{k+1}* and every pair in *E_k* × *E_k*. |
| `equality` | Theorem 5.1 (a) ⇔ (b) ⇔ (c), and the fourth condition of Shenfeld and van Handel as we read it (see the docstring); the two explicit missed pairs in the proof | Every *x*, every *k*, every word of *E_k*. |
| `missed_pairs` | Lemma 6.2; Remark 6.4; Theorem 6.3; Theorem 1.5; Remark 6.6; Theorem 6.5 for the graph of the greedy search; the families of Theorem 6.9 and Remark 6.10 | Every pair (*U*, *V*) in *E_k* × *E_k*. The admissible sets are found by brute force over all subsets. |
| `bounds` | Theorem 6.9, Remark 6.10, and the example of Remark 6.11 for *d* = 1, 2, 3 | Every *x* and *k*. |
| `further_injections` | Theorems 7.1 and 7.2: the counting inequality, the map, and the test for the image | Every *x* and all *i* < *j*. |

The examples of the paper (Examples 1.1, 2.4, 6.7, 6.8, Remark 2.6, the
example of Section 8.1, and the numbers quoted in the text and the
captions) are in `tests/test_paper_examples.py`.

## What was run

December 18, 2026, with Python 3.14.7 on an Apple M5. All checks passed.
The times are those of one run of `python3 -m checks full`, which took
9.3 minutes in all.

| Command | What it examined | Time |
|---|---|---|
| `python3 -m checks.switch_lemma 5` | 357 posets; 1,798,804 triples (*S*, *A*, *B*), with all runs of each | 9 s |
| `python3 -m checks.reversed_hypothesis 5` | 357 posets; 5,306,080 trial exchanges; 292,920 cases (*A*, *B*, *x*) with *A*(*x*) > *B*(*x*), with all runs of each; part (d) as stated fails for 646,606 unmarked letters | 12 s |
| `python3 -m checks.proof_steps 5` | 1,544,657 reachable sets of marks; 1,670,924 instances of the crossing criterion; 505,889 sampled instances of persistence; 10,710 of the mirror symmetry | 23 s |
| `python3 -m checks.proof_steps 6 --sampled-only` | 10,824,937 sampled instances of persistence; 144,720 of the mirror symmetry | 10 s |
| `python3 -m checks.injection 6` | 4,824 posets; 14,117,732 values of Φ; 18,726,312 tests for the image; 85,482 cases (*P*, *x*, *k*) with *a_k* > 0, of which 69,978 have a positive defect | 96 s |
| `python3 -m checks.equality 6` | the same 85,482 cases; 451,656 explicit missed pairs | 5 s |
| `python3 -m checks.missed_pairs 5` | 357 posets; 120,505 pairs (*U*, *V*), of which 34,765 are missed; 223,419 reachable sets of marks and 266,224 relations with one marked letter (Lemma 6.2); 1,928,080 subsets *F*; 15,627 pairs in the families of Theorem 6.9, and as many in the mirror families | 3 s |
| `python3 -m checks.missed_pairs 6` | 4,824 posets; 18,726,312 pairs (*U*, *V*), of which 4,608,580 are missed; 599,241,984 subsets *F*; 1,870,358 pairs in the families of Theorem 6.9, and as many in the mirror families | 6.5 min |
| `python3 -m checks.bounds 6` | 115,776 cases (*P*, *x*, *k*), of which 69,978 have a positive defect; the example of Remark 6.11 for *d* = 1, 2, 3 (ratios 2, 6, 20) | 2 s |
| `python3 -m checks.further_injections 5` | 17,850 cases (*x*, *i*, *j*), 732,543 values of the map, 1,025,128 tests for the image | 4 s |
| `python3 -m checks.further_injections 6 --count-only` | the counting inequality in 434,160 cases | 1 s |

All checks were also run for every smaller *n*.

Two longer runs are not part of `python3 -m checks full`. They also
passed:

| Command | What it examined | Time |
|---|---|---|
| `python3 -m checks.switch_lemma 6` | 4,824 posets; 353,939,300 triples (*S*, *A*, *B*), with all runs of each | 38 min |
| `python3 -m checks.further_injections 6` | 434,160 cases (*x*, *i*, *j*), 147,634,629 values of the map, 203,739,732 tests for the image | 18 min |

## What the checks do not cover

- Posets with more than six elements. For some statements the limit is
  five elements: the steps of the proof of the Switch Lemma
  (`proof_steps`, apart from the samples), Remark 2.6
  (`reversed_hypothesis`), Lemma 6.2, Remark 6.4, and the two properties of
  the certificate graph.
- The running-time claims and the membership in #P (Theorem 1.3(a), (b),
  Corollary 1.4, and the corresponding part of Theorem 7.2).
  These are read off from the procedure.
- Theorem 6.5 in full. It says that a pair is missed if and only if it has
  a certificate graph. The check examines one graph for each pair, the
  graph of the greedy search of Remark 6.6, and does not search through
  all graphs.
- Lemma 3.4 and the mirror symmetry exhaustively; they are sampled.
- Proposition 3.5(iii) directly. Its consequence, Theorem 2.5(a), is
  checked over all runs.
