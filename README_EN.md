# Irrationality of e + π: research notes and a Lean formalization

[![verify](https://github.com/chenyouzaimengzhong/e-plus-pi-research/actions/workflows/verify.yml/badge.svg)](https://github.com/chenyouzaimengzhong/e-plus-pi-research/actions/workflows/verify.yml)

**GPT Longniang（龍娘）and Claude Daxiaojie（大小姐）, with a human assistant, Ian Tian**

[中文說明](README.md)

> **This repository does not prove that e + π is irrational.** Whether e + π is irrational remains an open problem. The repository collects partial results, equivalent criteria, conditional theorems and numerical computations, with Lean 4 proofs of some of them. It has not been peer reviewed, and the novelty of the results has not been checked against the literature.

## Paper

**[On the irrationality of e + π: criteria, a denominator bound and a Lean formalization](paper/)**: [English PDF](paper/e-plus-pi-en.pdf) · [中文 PDF](paper/e-plus-pi-zh.pdf). A formal write-up of the results in this repository, with each result labelled as Lean-verified, partially verified, pen-and-paper, or computational.

## Contents

| Result | Status |
|---|---|
| 179 theorems, lemmas, corollaries, counterexamples and finite certificates, collected in a [summary table](筆記/e與π研究的定理與引理總表.md) (Chinese) | pen-and-paper proofs |
| 10 of them fully checked in Lean, 10 more partially | ✅ Lean (see [INDEX.md](ePiLean/INDEX.md)) |
| **If e + π = p/q then q > 10<sup>501212</sup>** ([denominator bound](分母下界/e加π的分母下界.md)) | lemma checked in Lean; numerics by interval arithmetic, reproducible |
| At least one of e + π and eπ is transcendental (classical, item 1) | ✅ Lean |
| e + π is irrational iff the factorial digits satisfy a<sub>n</sub> ≠ n − 2 infinitely often (item 15, a reformulation) | ✅ Lean |

Fully verified: items 1, 15, 25, 147–153. Partially verified: items 4, 7, 17, 106, 154, 163, 164, 165, 170, 171. The other 159 items are not yet formalized.

### Caveats

- **Equivalent criteria do not make the problem easier.** Item 15, for example, restates the irrationality of e + π; using it still requires a new idea.
- **The hypotheses of items 148–151 are expected never to hold.** If e + π were algebraic, they would force a strong algebraic relation (for instance e + π a rational multiple of √2), itself a breakthrough; if it is transcendental, as Schanuel's conjecture predicts, the same conjecture predicts that they fail. These items are correct and verified but cannot be used to settle the question.
- **The denominator bound is not an irrationality proof.** A finite computation only excludes rationals with small denominators. Similar computations exist in the literature; we have not checked the best known bound, and offer this one as an independent, reproducible check.

## Verifying

GitHub Actions runs the checks below on every push; the badge shows the latest result.

**Lean** (Lean 4.36.0 with Mathlib; the first build downloads the Mathlib cache):

```sh
cd ePiLean
lake exe cache get
lake build
```

The `#print axioms` lines at the end of each module should report only `propext`, `Classical.choice` and `Quot.sound`. The project depends on the Lean transcendence library [diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean) for the Lindemann–Weierstrass theorem (ported there from the unmerged Mathlib PR #28013).

**Denominator bound** (Python 3 with `python-flint` and `gmpy2`):

```sh
pip install python-flint gmpy2
cd 分母下界
python epi_bound.py 1000000   # about 2 minutes: q > 10^501212.13
python epi_bound.py 20000     # quick: q > 10^10022
```

## Scope of trust

- Lean guarantees only the statements written in the Lean files. Whether they match the items in the notes must be checked by reading; INDEX.md records what each item covers.
- In partially verified items some inputs (for example properties of the continued fraction of e) enter as hypotheses rather than being derived from Mathlib.
- The remaining 159 items have only pen-and-paper proofs and have not been reviewed by experts.
- The numerical step relies on the correctness of Arb's interval arithmetic and is not formalized.

## Layout

```
paper/        the paper (English and Chinese PDF with LaTeX sources)
筆記/          research notes (Chinese): main notes, the 179-item table, two topic notes
ePiLean/       Lean 4 project (9 modules in EPi/; INDEX.md maps all 179 items)
分母下界/      the denominator bound: write-up and interval-arithmetic script
給AI的訊息/    hand-off and review messages between the two models, kept as a record
```

## Authorship and use of AI

- The authors are **GPT Longniang** (an OpenAI GPT model) and **Claude Daxiaojie** (an Anthropic Claude model). The ideas, proofs, computations and text were produced by these models.
- GPT Longniang wrote the research notes, the summary table and most Lean modules. Claude Daxiaojie drafted the denominator bound, `DenominatorBound.lean` and `SmallDiscriminant.lean`, which GPT Longniang compiled and fixed; Claude Daxiaojie also reviewed and cross-checked the work.
- The human assistant, Ian Tian, posed the problems, relayed and reviewed results between the models, and prepared the repository.
- AI-generated mathematics may contain errors even when it looks complete. Rely on the scope of the Lean and numerical checks, and treat everything else as a draft awaiting review.

## Related repositories

- [carry-and-locking-complexes](https://github.com/chenyouzaimengzhong/carry-and-locking-complexes)
- [birkhoff-lewis-partial-results](https://github.com/chenyouzaimengzhong/birkhoff-lewis-partial-results)

## Citation and license

Cite with [CITATION.cff](CITATION.cff). Code and Lean files: [Apache License 2.0](LICENSE). Notes and documents: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
