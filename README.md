# Primitive Cycles of Prescribed Length for a Modular Recurrence

Author: **Iliya Ravesh**.

We study the recurrence `u(n+2) = (u(n) · u(n+1)) mod (u(n) + u(n+1))`, with `0 mod 0 = 0`. For every `N ≥ 3`, we construct infinitely many primitive bases of positive cycles with least period `N`, even up to cyclic rotation. The only positive primitive basis at period one is `(1)`, and no cycle has least period two.

This resolves the first conjecture in [MathOverflow question 513069](https://mathoverflow.net/questions/513069). The construction uses the Chinese remainder theorem. The separate question of eventual periodicity for arbitrary initial values remains open. [Left to Solve entry](https://lefttosolve.com/p/mo-513069)

- [Manuscript (PDF)](paper/MO513069.pdf) and [LaTeX source](Manuscript.tex)
- [Lean proof](MO513069.lean#L129), with main theorem `MO513069.infinitely_many_primitive_bases`
- [Lean verification transcript](lean-build.log)

## Verify the proof

Install Git and [Elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
lake update
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true MO513069.lean
```

The repository pins Lean **4.33.1** and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The main proof depends only on `propext`, `Classical.choice`, and `Quot.sound`. The least-period theorem depends only on `propext`.

To build the manuscript from source with a TeX Live installation, run `pdflatex Manuscript.tex` twice.

## Proof map

| Step | Formalization |
| --- | --- |
| Distinct cyclic offsets and adjacent sums | [Offset lemmas](MO513069.lean#L22) |
| Coprimality and a common dilation via CRT | [Arithmetic lemmas](MO513069.lean#L57) |
| Infinite family of primitive bases | [Main theorem](MO513069.lean#L129) |
| Least period and the cases of periods one and two | [Period theorems](MO513069.lean#L238) |

The manuscript proves distinctness up to cyclic rotation by showing that the minimum of the primitive basis strictly increases with the construction parameter.

## AI assistance

OpenAI Codex developed the theoretical argument and Lean formalization and assisted in drafting the manuscript. The Lean 4 kernel checked the formal proof.
