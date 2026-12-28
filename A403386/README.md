# Closed Walks of a Rolling Die: Formula, Proofs and Recurrences

Erik Bryant · Preprint, December 28, 2026 · **[Read the paper (PDF)](die_walks.pdf)**

Put a die on one square of an endless grid and roll it over its edges, 2n times. How many ways are there to end on the starting square with the die facing exactly the way it began?

The answers form OEIS sequence [A403386](https://oeis.org/A403386):

> 1, 4, 28, 232, 2108, 20464, 210432, 2286960, 26242524, ...

## Abstract

A die sits on a square of the infinite square lattice and is rolled over one of its bottom edges onto a neighboring square, $2n$ times. We count the walks that end on the starting square with the die in exactly its starting orientation. We prove an exact formula expressing the resulting integer sequence $a(n)$ in terms of three sequences, one for each dimension of the irreducible representations of $S_4$. The first is the square of the central binomial coefficient. For the second we give closed forms, a generating function in terms of the arithmetic–geometric mean, a recurrence of order 3, and an interpretation as a count of closed walks of a chess king. We also prove that, as $n\to\infty$, $a(n)$ is approximated by $\binom{2n}{n}^2/12$ with an error asymptotic to $12^n/(6\pi n)$. The third sequence, and hence $a(n)$, is known on general grounds to satisfy a linear recurrence with polynomial coefficients. We state explicit recurrences for both as conjectures, supported by exact and modular computation, and prove lower bounds on the size of any telescoping proof.

## Main results

**Proven**

- An exact formula (Theorem 1), where $W(n)$ and $T(n)$ are defined in the paper:

$$a(n)=\frac{1}{12}\left(\binom{2n}{n}^2+2W(n)+3T(n)\right)$$

- $W(n)$ counts the closed $n$-step walks of a chess king that may also stand still in four different ways (Proposition 4).
- About one closed walk in twelve restores the die, and the size of the error is known (Proposition 2):

$$a(n)-\frac{1}{12}\binom{2n}{n}^2\sim\frac{12^n}{6\pi n}$$

**Conjectured**

- An order-9 recurrence for $T(n)$ (Conjecture 8) and an order-14 recurrence for $a(n)$ (Conjecture 9). Both hold exactly for all terms up to $n=500$, and modulo a prime up to $n=600$.

## Open problem: collaborators welcome

The recurrence for $T(n)$ has not been proven. Section 7 of the paper sets up a proof by creative telescoping and shows how large the computation must be. Koutschan's `HolonomicFunctions` (Mathematica) and Lairez's `Periods` (Magma) are natural tools, and we have not tried either. If you would like to work on this, or on a closed form for $T(n)$, please [open an issue](https://github.com/erikbryant/oeis/issues).

## Files

| File | Contents |
|---|---|
| `die_walks.pdf`, `die_walks.tex` | The paper and its source |
| `generate_terms.py` | Counts the die's walks directly |
| `terms.txt` | Exact $a(n)$ for $n=0$ to $101$ |
| `fit_recurrences.py` | Finds and checks the conjectured recurrences |
| `recurrence_T.txt`, `recurrence_a.txt` | The recurrences of Conjectures 8 and 9 |
| `combine_recurrences.sage` | Combines the recurrences for the three parts into one for $a(n)$ |
| `requirements.txt` | Python package needed by `fit_recurrences.py` |

In the recurrence files, line $i+1$ lists the coefficients of $p_i(n)$, constant term first, where $\sum_i p_i(n)\thinspace s(n+i)=0$ and $s$ is $T$ or $a$.

## Reproducing the results

```bash
python3 generate_terms.py 20         # a(0) to a(20) by direct count

pip install -r requirements.txt
python3 fit_recurrences.py probe     # lower bounds on order and degree
python3 fit_recurrences.py tables    # tables of minimal degrees
python3 fit_recurrences.py T         # rebuild and check recurrence_T.txt
python3 fit_recurrences.py a         # rebuild and check recurrence_a.txt (slowest)

sage combine_recurrences.sage        # needs SageMath and ore_algebra

make                                 # build the PDF (needs latexmk and LuaLaTeX)
```

`ore_algebra` is available at <https://github.com/mkauers/ore_algebra>.

## Related work

The estimate $a(n)\sim 16^n/(12\pi n)$ was first proved by Ratrat in [*Equidistribution of cube orientations along closed square-lattice walks*](https://github.com/RatmmmhSquishyRat/a403386-cube-walks) (December 20, 2026). Section 1 of our paper compares the two.

## How to cite

> Erik Bryant, *Closed Walks of a Rolling Die: Formula, Proofs and Recurrences*, version 1.0.0, preprint, December 28, 2026. https://github.com/erikbryant/oeis/tree/main/A403386

```bibtex
@misc{bryant2026diewalks,
  author = {Bryant, Erik},
  title  = {Closed Walks of a Rolling Die: Formula, Proofs and Recurrences},
  year   = {2026},
  month  = dec,
  note   = {Preprint, version 1.0.0},
  url    = {https://github.com/erikbryant/oeis/tree/main/A403386}
}
```

## License

- **Paper** (`die_walks.tex`, `die_walks.pdf`) and this README: [CC BY 4.0](LICENSE-paper.txt). You may share and adapt them if you give credit.
- **Programs and data** (all other files): [MIT License](../LICENSE).

## Status and acknowledgment

This is a preprint and has not been peer reviewed. Claude, an AI system developed by Anthropic, proposed the problem following the author's guidance and was used in developing the proofs, programs, computations and text. Corrections are welcome as [issues](https://github.com/erikbryant/oeis/issues).
