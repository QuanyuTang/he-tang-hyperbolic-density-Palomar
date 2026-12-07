# He–Tang inequality for hyperbolic densities

**Author** Quanyu Tang

Codex developed the Lean 4 formalization from the original informal proof.

The companion preprint is available on Hexagon.
[An additive inequality for the hyperbolic metric, 2612.00715v1](https://hexagonmath.org/2612.00715v1)

Palomar registered the formalization at commit
`e424e28cd5b8965eaab7105ab12065916f6c72bf`.
[PALOMAR-2026-12-07-000063 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000063&version=1)

Let $H\subset\mathbb C$ be a hyperbolic domain and let $D_1,D_2\subset H$
be simply connected domains. For $z\in D_1\cap D_2$, let $U$ be the
component of $D_1\cap D_2$ containing $z$. Then

$$
\lambda_U(z)+\lambda_H(z)\leq\lambda_{D_1}(z)+\lambda_{D_2}(z).
$$

The densities are normalized by $\lambda_{\mathbb D}(0)=1$. The Lean
development defines the density through pointed holomorphic disks and
proves that it agrees with the reciprocal derivative of a pointed disk
covering, as in the manuscript.

Taking $H=D_1\cup D_2$ when that union is hyperbolic gives Conjecture 6.1 of
He and Tang. [On Fuchs's additive intersection problem for the hyperbolic metric](https://arxiv.org/abs/2603.16676v1)

The Lean proof lifts the two subdomains through the same disk covering of $H$.
It then uses inversion to reduce the disk inequality to a comparison of
analytic capacity. The development proves the case of Smith's inequality
for continua containing a common closed unit disk by compact approximation
and comparison of the capacity increments of growing disks.
[Smith, §18](https://hdl.handle.net/1842/16312)

## Lean verification

The theorem is `HeTang.ambient_additive` in [Solution.lean](Solution.lean).
[Challenge.lean](Challenge.lean) gives the statement and definitions for
Palomar's Comparator. The proof depends on `propext`, `Classical.choice`,
and `Quot.sound`.

```sh
lake exe cache get
lake build
```

GitHub Actions also runs Comparator with the toolchain's bundled NanoDa
and con-ron kernels. [Palomar submission guide](https://palomar-registry.org/how-to-submit)

The proof uses adapted versions of Will (Ziang) Li's uniformization and
boundary-analysis proofs, the Riemann mapping theorem in Vincent Beffara's
RMT4, and the Koebe distortion proof in OpenAI Math.
[RiemannDynamics](https://github.com/will1491/RiemannDynamics/commit/b3fa37cc0f18a23ea66b654ea3f73eb472129010),
[RMT4](https://github.com/will1491/RMT4/commit/7e092cd5e347a1ee01afb165dd6ab043082e0f4d),
[OpenAI Math](https://github.com/openai/math/commit/adc7f1241b42e322a6451854ab7e4b4c146bf78a)
