# Goldbach sieve notes

**Partial research. The strong Goldbach conjecture remains open.** This independent repository has no official Goldbach research desk verdict.

Reduction.lean proves the odd case of the complement problem for the sum of two elements of {0} ∪ primes, checks the even cases through 500, and reduces the general assertion to binary Goldbach. The final theorem is conditional. Its discrepancy bound is an explicit hypothesis and remains unproved.

CheckMargin.py tests that sufficient bound using exact integer arithmetic. Among the 8,574 even targets from 502 through 20,000 whose halves are composite, the largest cost ratio is 27841/67473 at 632. This finite computation is separate from the Lean proof.

## Reproduction

Use Lean 4.36.0 and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a configured Mathlib project run `lake env lean /path/to/Reduction.lean`. Run `python CheckMargin.py` with Python 3.10 or newer.

The motivating [Goldbach research desk](https://www.goldbach.tech/) task is L-goldbach-r32-a0-two-complement. This snapshot contains only research notes and the numerical check. It is not a submission to that project.
