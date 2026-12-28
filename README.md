# The computational complexity of stability for polynomial and analytic differential equations in four or more dimensions

Lean 4 formalization of Jun Liu’s paper *The computational complexity of stability for polynomial and analytic differential equations in four or more dimensions*,
[Hexagon 2612.09695v2](https://hexagonmath.org/abs/2612.09695) (December 2026).
[Read version 2 (PDF)](paper/computational-complexity-of-stability-2612.09695v2.pdf).

Version 2 adds Lyapunov stability results for isolated equilibria. The [complete Lean 4 proofs](https://github.com/j49liu/computational-complexity-of-stability/tree/6f94b6ba84659d70df4679f1092eb9c4ae91a8e1) include both constructions in Appendix D. The [theorem guide](THEOREMS.md) links each result to its checked Lean statement. [Paper.lean](Stability/Paper.lean) lists the modules in manuscript order.

[Version 1 (PDF)](paper/computational-complexity-of-stability-2612.09695v1.pdf) cites [proof revision `b92d2c7`](https://github.com/j49liu/computational-complexity-of-stability/tree/b92d2c7db60faefda041231b55e9e31b7299ee03).

## What Lean proves

[Theorem 1.1](Stability/Section01/Results.lean) gives the exact classifications in every fixed physical dimension $n\ge4$. The geometry required by both lower bounds is proved in the library. All completeness statements use computable many-one reductions on the given input domains.

| Inputs | LS | LAS | GAS |
|---|---|---|---|
| Rational polynomial lists | $\Pi^0_3$-complete | $\Sigma^0_3$-complete | $\Pi^0_2$-complete |
| Entire Taylor programs, including the restriction to nonpolynomials | $\Pi^0_3$-complete | $\Sigma^0_3$-complete | $\Pi^0_2$-complete |
| Local Taylor programs, including the restriction to nonpolynomial germs | $\Pi^0_3$-complete | $\Sigma^0_3$-complete | Outside the local model |

The polynomial row also holds at every sufficiently large fixed exact degree. One threshold works in all these dimensions. Theorem 8.1 and Corollary 10.2 cover every exact degree $d\ge2$ in sufficiently large fixed dimensions.

[The strengthened Theorem 1.1](Stability/Section01/IsolatedResults.lean) gives all three classifications for polynomial lists and entire Taylor programs under the same restrictions. Zero is the only equilibrium, all solutions exist for all forward time, and the forward images of each bounded set have bounded union. The entire fields may also be globally Lipschitz and nonpolynomial. [Appendix D](Stability/AppendixD/Rotations.lean) supplies the four-dimensional LS reduction.

[Theorem 4.1](Stability/Section01/Results.lean) gives a single primitive-recursive map. Its field is LAS exactly when $W_e$ is cofinite and GAS exactly when $W_e=\mathbb N$. For any fixed $K>1$ and order $k$, the origin is the unique equilibrium, the $k$-jet vanishes and all forward solutions satisfy $|\Phi_t(x)|\le K|x|$. The threshold may depend on $K$ and $k$. [The Taylor family](Stability/Section01/Simultaneous.lean) realizes both tests on one nonpolynomial globally Lipschitz field per input. [Corollary 11.1](Stability/Section01/Results.lean) gives the classifications with strict componentwise tail bounds.

[Theorem 7.3](Stability/Section01/Results.lean) uses a common threshold for exact homogeneous degrees in all dimensions at least four. LS is $\Sigma^0_2$-complete for either parity, even with nonisolated zeros. Every nonzero initial point in the reduction has a complete trajectory in its own annulus away from zero. For odd degrees at or above the threshold, LAS and GAS are $\Sigma^0_1$-complete. The negative examples in the attraction reduction have finite escape.

[Theorem 7.4](Stability/Section07/IsolatedClassification.lean) treats isolated zeros of homogeneous fields. At every positive even degree the origin is unstable. At sufficiently high odd degrees, LS remains $\Sigma^0_2$-complete in each fixed dimension at least four. Every trajectory in the reduction is bounded forward in time. Almost every trajectory converges to zero, yet every neighborhood of zero contains a nonconstant periodic orbit.

[Corollary 10.4](Stability/Section10/IsolatedCorollary.lean) retains uniqueness of the equilibrium in sufficiently large fixed dimensions at every exact degree from two for general polynomial LS and every odd degree from three for homogeneous LS.

## How the construction works

[The interpreter and countdown circuits](Stability/Section07/ChartCircuit.lean) use [smooth tubes](Stability/Section06/PeriodSegmentEmbedding.lean) in three coordinates. [The local formulas agree on overlaps](Stability/Section06/PeriodSegmentCoincidence.lean), and [the six crossing tests](Stability/Section06/PeriodSegmentPaths.lean) allow approximation by rational functions. The transverse coordinates are ordered right stack first, left stack second. [The determinant calculation](Stability/Section06/PeriodSegmentJacobian.lean) fixes the sign of the frame used throughout the construction.

[Lemma 6.2](Stability/Section07/ChartLemma.lean) gives a single polynomial chart. It decodes each passage, lifts [every bi-infinite execution](Stability/Section07/ChartBiInfinite.lean) and checks [every inspection visit](Stability/Section07/ChartInspect.lean) in a complete epoch. [Corollary 6.3](Stability/Section07/ChartEvery.lean) includes finite paths starting or ending at the midpoint of the idle success edge. [Lemmas 7.1 and 7.2](Stability/Section07/RadiusTheorems.lean) use the same constants and the same family for late returns and for the orbit starting at the prescribed squared radius.

## Other results

[`Stability.Isolation.theorem_3_1`](Stability/Section01/IsolatedResults.lean) proves **Theorem 3.1** for the sparse polynomial and entire Taylor decoders. LS is $\Pi^0_3$-complete in every physical dimension at least four. For each jet order $k$, one degree threshold works in all these dimensions. Both answers of the reduction have zero $k$-jet, forward existence and bounded forward images of bounded sets. The Taylor reduction can also require a nonpolynomial, bounded, globally Lipschitz field. The [first construction](Stability/Section03/LSTheorem.lean) allows other equilibria.

[`WindowCode.lemma_4_2`](Stability/AppendixA/WindowTheorem.lean) proves **Lemma 4.2** for one fixed finite reversible two-stack graph. It validates the input on every complete epoch, writes both displays, and moves the tape window between epochs. Every missing input admits a bi-infinite execution with at most $C_0(T+1)^2$ edges per epoch, including the idle success edge.

[`Stability.exact_degree_ls`](Stability/Section08/ExactLS.lean) proves **Theorem 8.1**. In all sufficiently large fixed dimensions, polynomial LS is $\Pi^0_3$-complete at every fixed exact degree $d\ge2$. The proof chooses one family from Theorem 3.1 with zero first jet, applies the quadratic lift and then adds [two contracting coordinates](Stability/Section10/DegreePadding.lean).

[`Uniform.homogeneous_ls`](Stability/Section08/TensorFinal.lean) proves **Theorem 8.2**. For one fixed dimension threshold and every exact degree $d\ge3$, homogeneous LS is $\Sigma^0_2$-complete. [Lemma 8.3](Stability/Section08/UniformBound.lean) supplies the integral estimates. The proof uses an [ordered tensor lift](Stability/Section08/TensorReduction.lean) for degree three, a [scalar clock](Stability/Section08/LossLS.lean) for degree four and [even increments](Stability/Section08/EvenRaise.lean) for larger degrees. The resulting dimension threshold is larger than the one in the manuscript.

[`Reward.Detector.affine_tests`](Stability/Section09/DetectorWitness.lean) proves **Lemma 9.2**. The fields use three fixed lists of rational polynomials. The tests include one nonnegative validity polynomial. For every missing positive input $n$, the selected solution has a primitive bounded by $K_e 2^{Ln}$ with fixed $L$ and primitive-recursive $K_e$. A pair of coordinates rotates with angular speed whose square is prime on every forward recurrent valid solution.

[`Reward.lemma_9_3`](Stability/Section09/RewardLemma.lean) proves **Lemma 9.3**. The polynomial field on the product of four spheres has a complete flow on each label level. On every positive level outside the missing labels all invariant probabilities have mean reward at most $-1$. Every missing label admits an all-real solution with reward at least $4$ throughout.

[`Reward.polynomial_attraction`](Stability/Section09/PolynomialFamily.lean) proves **Theorem 9.1**. In fixed dimension and degree, the same primitive-recursive family tests cofiniteness by LAS and fullness by GAS. Every field has an inward radial leading term, a zero first jet, LS, a unique equilibrium, uniformly bounded forward images of bounded sets and no nonzero returning solutions.

[`Moments.Polynomial.Raw.uniform_quadratic_lift`](Stability/Section10/MomentUniform.lean) proves **Theorem 10.1** with a single compiler taking $N\ge1$, $D\ge2$ and a list of rational polynomial rows as inputs. The input field has degree at most $D$ and zero value and derivative at the origin. The primitive-recursive compiler produces a field of exact degree two on $\binom{N+D}{D}-1$ coordinates. LS and LAS are equivalent in both directions. Under the Euclidean inward inequality, GAS is equivalent as well and all forward solutions from each bounded set stay uniformly bounded. Every equilibrium and every returning trajectory lies on the polynomial graph. [`encoded_lift`](Stability/Section10/MomentTheorem.lean) gives these conclusions on the list codes for $N\ge2$.

[`exact_degree_attraction`](Stability/Section10/Attraction.lean) proves **Corollary 10.2**. The dimension threshold works for all exact degrees $d\ge2$. The reduction retains LS, forward existence and boundedness, uniqueness of the equilibrium and absence of nonconstant periodic orbits.

[`Factor.no_weak_ls`](Stability/Section10/WeakClassification.lean) strengthens Theorem 8.1. The classification holds even when every input lacks a local positive-definite analytic function with nonpositive Lie derivative. [`Cubic.fixed_factor`](Stability/Section10/CubicFactor.lean) proves the obstruction for a nine-dimensional quadratic GAS field. [`no_weak_attraction`](Stability/Section10/Attraction.lean) applies the same obstruction to LAS and GAS, proving **Corollary 10.3**.

The proof of Theorem 3.1 starts with [row finiteness](Stability/Section03/LSSigns.lean), compiles a [finite word of flows](Stability/Section03/LSSynthesis.lean), and realizes the word by [polynomial lists of exact degree](Stability/Section03/FixedDegree.lean). It checks [passage and launch on the maximal flow](Stability/Section03/LSRealized.lean), [cubic damping](Stability/Section03/LSCompactDamping.lean) and the [prescribed jet](Stability/Section03/LSFlatCoded.lean). [`LocalConsequences`](Stability/Section01/Local.lean) lists the resulting classifications. The first pair of real coordinates is implicit in `Space n`, so `Space (n+2)` has physical dimension `n+4`.

[Theorem 2.1](THEOREMS.md) includes the scalar case and Taylor programs on supplied balls. [`StrictTaylor.ls_complete`](Stability/Section11/LocalStrict.lean) proves LS completeness for local and entire names with strict componentwise cutoffs. [`Counter.Print.numbered_compiler`](Stability/AppendixA/CounterNumbered.lean) proves the binary machine reduction in Lemma A.1.

[Proposition 11.2](Stability/Section11/EndpointDecision.lean) proves decidability of polynomial LAS and GAS in every dimension at the Euclidean growth bound $K=1$. The proof includes a [primitive-recursive real quantifier elimination procedure](Stability/Section11/QEProjection.lean) for sign conditions on sparse rational lists. The five modules `SturmSigns`, `SturmJumps`, `SturmIndex`, `SturmTarski` and `SignSamples` adapt Jun Liu’s [planar homogeneous stability proofs](https://github.com/j49liu/planar_hgas_lean) to this toolchain. The symbolic algorithm for varying degrees and list lengths is proved here.

For the growth bound $K=1$ with a unique equilibrium, [Proposition 11.3](Stability/Section11/AnalyticEndpoint.lean) proves that analytic LAS is $\Sigma^0_1$-complete in every dimension at least two. Lean also proves the [isolated-zero Łojasiewicz inequality](Stability/Section11/PowerIsolated.lean) used in the certificate proof.

The alternative analytic constructions in [Appendix B](Stability/AppendixB/FiveFlowCriterion.lean) and the [endpoint analytic GAS classification](Stability/Section11/NonexpansionGAS.lean) are independent proofs. [`Certificates.lyapunov`](Stability/Section12/Lyapunov.lean) applies the LS classification to uniformly semidecidable certificate searches.

[Theorem C.1 and Corollary C.5](Stability/AppendixC/SlitClassification.lean) are checked independently of the geometric construction. In every physical dimension at least five, LAS and the absence of nearby nonconstant periodic orbits are $\Sigma^0_3$-complete for entire Taylor programs even with a unique equilibrium, forward existence and any prescribed growth bound $K>1$. One computable family has a common jet through any prescribed order, tests cofiniteness by LAS and tests fullness by GAS. [Lemma C.2](Stability/AppendixC/SlitEffective.lean) supplies the rational coefficients, their uniform computation and absolute tail bounds.

[`Certificates.analytic_misses_global`](Stability/Section12/AnalyticCertificates.lean) applies this family to searches for LAS certificates. Every uniformly semidecidable search sound for LAS misses some GAS field in this family. This holds for local and entire names. It allows a different verifier for each fixed order and growth bound.

### Earlier detector proofs

[Section09/SLL](Stability/Section09/SLL) contains the source dependencies of the ordinary-time detector from the [homogeneous GAS project](https://github.com/j49liu/gas_decidability_lean/tree/f913f5c0d3ad317e390afe064b74ac434246dbd9). The [copyright](Stability/Section09/SLL/COPYRIGHT) and [Apache 2.0 license](Stability/Section09/SLL/LICENSE) accompany the adapted modules. Their imports use the local `Stability.Section09.SLL` prefix. The port updates the proofs for Lean 4.34.1, including changes to probability measures and matrix coercions. The axiom audit includes all these modules.

[Corollary 12.1](Stability/Section12/Classification.lean) shows that every sound, uniformly semidecidable search for LAS certificates misses a GAS input. This holds with the zero jet, unique equilibrium and growth bound of Theorem 4.1. Even a $\Sigma^0_2$ predicate that implies LAS must miss a GAS input.

## Scope of the checks

The map in [THEOREMS.md](THEOREMS.md) records the representations and proof variants. Lemma 5.1 treats continuous fixed-endpoint homotopies between piecewise $C^2$ paths. [Lemma A.2](Stability/AppendixA/TapeBound.lean) compiles two deterministic algorithms with word ports and two-sided work tapes into a reversible stack program. The proof bounds time and space in terms of the word lengths and both running times. The space bound includes work stacks, bottom markers and history. The ordered tensor construction in Theorem 8.2 gives a larger sufficient dimension than the manuscript's symmetric construction.

## Cubic obstruction sources

The fourteen `CubicObstruction*.lean` modules in Section 10 adapt Jun Liu's [homogeneous Lyapunov counterexample](https://github.com/j49liu/homogeneous-lyapunov-counterexample-lean/tree/0e39542d3ec6a49b287df47ebeb85d129cf8b55c) via the PlanarHgas proof. These files retain the original namespace, per-file source notices and [Apache 2.0 license](Stability/Section10/CubicObstructionBasic.lean). Imports and proof details have been adapted to this project's toolchain. The derivative bounds for the perturbed flow, quadratic lift and stability reductions are in the adjoining Section 10 modules.

## Build and audit

Use the pinned toolchain in `lean-toolchain` and the dependency revisions in `lake-manifest.json`. From a fresh checkout with Elan, Git and Python 3 available, run the following commands in this directory.

```sh
lake env lean --version
bash .lake/packages/deciding-stability-in-the-plane/fetch-proofs.sh
lake exe cache get
python3 verify.py
```

The first command initializes Lake's package directory. The script in the [planar dependency](https://github.com/j49liu/deciding-stability-in-the-plane/tree/91f47b555e5e02db4c31f6ce9fd7b3430e2ff73f) checks out the pinned [single-fold proof](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/SingleFold). Both dependencies are built with this project's Mathlib revision. With the packages and proof sources already present, only `python3 verify.py` is needed.

The verifier checks the import list, builds `Stability` and runs [Audit.lean](Audit.lean). It checks every local declaration, including private lemmas, for transitive axiom dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. It also checks the named results in manuscript order and prints the types of central results, including their hypotheses. Passing the audit certifies the Lean statements with their stated hypotheses. The [guide](THEOREMS.md) explains their mathematical scope.

For an individual result, use its module path. For example, `lake build Stability.Section11.ExpProgram` checks the coefficient and tail algorithm. Import `Stability` for the entire companion.
