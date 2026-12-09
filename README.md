# Infinitely many primitive bases for each period at least three

[Read the paper (PDF)](paper/MO513069.pdf)

This resolves Conjecture 1 in [MathOverflow 513069](https://mathoverflow.net/questions/513069), with the necessary exception at length 1. At length 1 every positive fixed point has the same primitive basis `(1)`. Length 2 is impossible by commutativity. For every length `N ≥ 3` there are infinitely many primitive bases with least period exactly `N`. The second conjecture, eventual periodicity for arbitrary seeds, remains open. [Left to Solve entry](https://lefttosolve.com/p/mo-513069)

Fix $N\ge3$. With indices cyclic modulo $N$, let $c_i=i$ for $0\le i<N-1$ and let $c_{N-1}=2N$. Put $M=2(4N)!$. For each integer $T>2N$, define

$$
a_i=1+2M(T+c_i), \qquad m_i=1+M(2T+c_i+c_{i+1})=(a_i+a_{i+1})/2.
$$

The $c_i$ are distinct. The adjacent sums $c_i+c_{i+1}$ are the distinct numbers $1,3,\ldots,2N-5$ and $3N-2,2N$. For either list, every positive difference $d$ is at most $4N$, hence divides $M$. If an integer divides two distinct $a_i$, it divides their difference $2Md$ and is coprime to $2M$, since each $a_i\equiv1\pmod{2M}$. As $d\mid M$, the common divisor is $1$. Applying the same reasoning with $M$ and the adjacent sums shows that the $m_i$ are pairwise coprime. Each $m_i$ is odd.

The product $a_i a_{i+1}$ is invertible modulo $m_i$, since $a_i$ and $a_{i+1}$ are coprime and $m_i$ divides their sum. The Chinese remainder theorem therefore gives a positive odd $s$ satisfying all congruences

$$
s a_i a_{i+1}\equiv a_{i+2}\pmod{m_i}.
$$

Both sides are odd, so these congruences hold modulo $2m_i=a_i+a_{i+1}$. The bound $T>2N$ gives $a_{i+2}<a_i+a_{i+1}$. Multiplying the congruence and the bound by $s$ proves

$$
(sa_i)(sa_{i+1})\bmod(sa_i+sa_{i+1})=sa_{i+2}.
$$

The entries are distinct, so the least period is exactly $N$. Their common gcd after scaling is $s$, so dividing it out returns the specified basis. The smallest entry of that basis strictly increases with $T$, giving infinitely many different bases even when cyclic rotations are identified.

The previously merged [PR #60586](https://github.com/lefttosolve2/open-math-agents/pull/60586) addresses a separate assertion about which triples admit a dilation. The theorem here concerns the infinitude of primitive bases at every length at least three.

### Lean verification

Lean 4.33.1 checked `MO513069.lean` with the project's pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The complete construction reports only `propext`, `Classical.choice`, and `Quot.sound`. The least-period theorem reports only `propext`.

From this directory, with [Elan](https://github.com/leanprover/elan) installed, fetch the pinned dependencies and check the proof.

```sh
lake update
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true MO513069.lean
```
