# Continuous selections for sets of n points: every prime is needed

For a Hausdorff space X let [X]ⁿ be the family of its subsets with exactly n points, and let F_n(X) be the
family of its nonempty subsets with at most n points, with the Vietoris topology. A *continuous selection*
for such a family 𝒟 is a continuous map g : 𝒟 → X with g(S) ∈ S for every S ∈ 𝒟.

J. A. Cruz Chapital (2022) proved that it is enough to look at prime numbers: if [X]^p has a continuous
selection for every prime p, then F_n(X) has one for every n. We show that no prime can be left out, and
more:

**Theorem.** Let P be a nonempty set of primes. There is a zero-dimensional scattered Hausdorff space X
such that for every n ≥ 1

* [X]ⁿ has a continuous selection if and only if n is not a sum of elements of P;
* F_n(X) has a continuous selection if and only if n < min P.

This answers four questions of V. Gutev (*Extension of hyperspace selections*, arXiv:2310.19085v2, Section
6). For Questions 53 and 54 we found no earlier answer. The answers to Questions 47 and 49 also follow in
one step from work of others, see below.

| Question | The paper asks | Answer | P | Lean |
|---|---|---|---|---|
| 47 | If F₂(X) and [X]ⁿ have continuous selections for some n > 2, does F_n(X) have one? | no (n = 4) | {3} | `question_47` |
| 49 | If X is a (zero-dimensional) scattered space with a continuous weak selection, does [X]³ have a continuous selection? | no | {3} | `question_49` |
| 53 | If m > n ≥ 2 and F_m(X) \ F_n(X) has a continuous selection, does [X]^k have one for some k > m? | no (m = 3, n = 2) | {2, 5} | `question_53` |
| 54 | Is there n ≥ 2 such that a continuous selection for F_n(X) always gives one for every F_k(X) with k ≥ n? | no | {p}, p > n | `question_54` |

* [PROOF.md](PROOF.md): the complete proof, about four pages.
* [EveryPrime.lean](EveryPrime.lean): the same proof in Lean 4 with Mathlib. The theorem is
  `exists_space`; `every_prime_is_needed` is the case of one prime.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | The theorem and the four answers. All of it is formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not formalised | The remarks in Section 5 of PROOF.md. |
| Not checked | No mathematician has reviewed the text yet. That we found no earlier answer does not prove that there is none. |

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
python3 check/definitions.py    # compares the copied definitions with those of Formal Conjectures
```

The checks take about one minute after the download. [check/results.txt](check/results.txt) is the output
of our run. The definitions of a selection and of F_n(X) are copied unchanged from [Formal
Conjectures](https://github.com/google-deepmind/formal-conjectures) (`Chapter17.lean`). The definitions of
[X]ⁿ and of a scattered space are ours; they stand at the top of the Lean file. In Lean, "n is a sum of
elements of P" is written `n ∈ AddSubmonoid.closure P`.

## What is not ours

**The questions and the theorem about primes.** The questions are from Gutev's survey; Question 53 goes
back to Cruz Chapital. The theorem that prime numbers suffice is his.

**The space for p = 3.** Between any two real numbers put isolated points, and let the short ones converge
to points over their ends, with a twist from one end to the other: a space of this kind with three points
between any two reals was published in December 2026 in
[OurGoldbachProofs/topology-selection-and-covering](https://github.com/OurGoldbachProofs/topology-selection-and-covering)
(`BookProblem383.lean`). It has a continuous selection for F₂ and none for F₃, which answers Question 43
of the survey (Problem 383 of *Open Problems in Topology II*).
[topology-by-example](https://github.com/DRMacIver/topology-by-example) has another space with this
property (TBE-OP-1765, December 2026). Our space for P = {3} is of the first kind. What we add is the
general theorem: all primes, all numbers n, and several primes together.

**Questions 47 and 49.** Neither of these two sources mentions these questions, but both spaces answer
them. They are scattered and zero-dimensional, which gives Question 49. By a theorem of Cruz Chapital a
continuous selection for F₂(X) gives one for [X]⁴, which gives Question 47 with n = 4.

**The condition "n is a sum of elements of P".** A. Mostowski (1945) found the same kind of condition for
the axioms of choice for families of n-element sets.

## Sources, and how we know them

"Read" means that the passages named here were read in the source itself.

| Source | Used for | How |
|---|---|---|
| V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2 (2024); Questions Answers Gen. Topology 43 (2025) | Questions 43–54, Theorems 6.1–6.14 | the arXiv version read, the journal version not |
| J. A. Cruz Chapital, *Continuous selections and prime numbers*, Topology Appl. 305 (2022), arXiv:2004.08496 | prime numbers suffice; F₂(X) gives [X]⁴ (Theorem 4 of the arXiv version) | the arXiv version read, the journal version not |
| OurGoldbachProofs, `BookProblem383.lean` (December 2026) | a space with a continuous selection for F₂ and none for F₃ | definitions and statements read, not compiled |
| topology-by-example, TBE-OP-1765, `TwistedSpace.lean` (December 2026) | another such space | definitions and statements read, not compiled |
| N. Jiang, *Vietoris continuous selections on finite sets*, Questions Answers Gen. Topology 25 (2007) | Theorem 6.7 of the survey, used in a remark | quoted from the survey |
| A. Mostowski, *Axiom of choice for finite sets*, Fund. Math. 33 (1945) | the condition on sums of primes, in a remark | not read, cited from general knowledge |

## How this was made

AI agents (Claude, by Anthropic) found the theorem and the proof, wrote the Lean file and wrote this text,
on 29 and 30 December 2026. Other AI agents that saw nothing but the statement and the proof searched it
for an error; they found gaps in the wording and one wrong remark, which are repaired. No human
mathematician has taken part yet. Corrections and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
