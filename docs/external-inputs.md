# External inputs and their precise scope

This record distinguishes sources actually read from theorem statements quoted
in the main draft.  It is not a list of assumptions admitted into Lean.

## Li–Liu–Mubayi endpoint construction

The exact dated manuscript has been found and read in full:

- Heng Li, Xizhi Liu, Dhruv Mubayi, *The complete structure of possible Turán
  densities in large uniformities*, September 15, 2026, 20 pages.
- Original file: `paper/external/quadratic_compiler_endpoint_intervals_short(4).pdf`.
- Persistent source identifier: `libfile_5fad77b4ca748191a6570c104ffce634`.
- The date and authors match the source specified in the present draft.

The required output is stronger than membership in the arbitrary-family
spectrum: the interval must be approximated by the particular finite
10-uniform templates, all with the same collision bounds `(10,15,3)`.
The proof of Theorem 1.2 supplies exactly the required Lagrangian limits before
using closedness of the family spectrum.  Therefore that closedness theorem
is not needed to extract the seed used here.

The source dependency chain is:

1. Section 2.1, Lemma 2.1: rooted caterpillars with leaf counts in
   `{5,...,14}`; the root entry of a resolvent is represented by compositions
   `t ↦ (s-d/s-t)⁻¹`.  Positive definiteness, a uniform contraction bound
   `9/16`, continuity of the infinite-prefix limit, and overlap of consecutive
   symbolic branches are established for `99/20 ≤ s ≤ 101/20`.
2. Section 2.2, Proposition 2.2 and Claim 2.3: auxiliary simple 4-graphs,
   quantitative control of unequal class weights, and an exact formula for a
   weighted maximum.  The proof solves a positive definite quadratic problem
   and uses four reserve indices to obtain feasible optimizing weights.
3. Section 2.3, Lemma 2.4: quantitative stability estimates for the two
   auxiliary 3-graphs on a cyclic pair of vertex classes.
4. Section 2.4, Proposition 2.5 and Claims 2.6–2.7: the actual 10-graphs,
   localization of all maximizing weights in one common compact feasible
   set, and a uniform asymptotic expansion with a term of order `n⁻⁴` and
   error of order `n⁻⁵`.
5. Section 3, proof of Theorem 1.2 and Claim 3.1: compact maximization preserves
   uniform convergence; prefix intervals overlap and shrink, producing the
   full interval at fixed `n`; intervals for consecutive large `n` overlap and
   approach the minimum Lagrangian.
6. Appendix A of the present draft: the same finite templates have 15 labels
   and an auxiliary graph of maximum degree 3.

Only these dependencies of Theorem 1.2 are required.  The subsequent proof of
the full large-uniformity family-spectrum classification need not be imported.
The enormous fixed constants in the construction should remain symbolic
parameters with verified bounds; no edge set on billions of vertices should
be explicitly enumerated by the prover.

### Exact proof units for the endpoint seed

The following is a decomposition of the proof actually present in that PDF,
not a proposed collection of axioms. The analytic and actual graph proof
units have now been connected: `EndpointSeed.lean` compiles with the
unconditional theorem `SingleTuran.Endpoint.endpoint_seed : EndpointSeed`.

| Unit | Precise output to prove | Source |
| --- | --- | --- |
| Finite continued fractions | For `d ∈ {5,…,14}` and `99/20 ≤ s ≤ 101/20`, the map `t ↦ 1/(s-d/s-t)` takes `[0,3/4]` into itself and is Lipschitz with constant `9/16`. | Lemma 2.1(1), pp. 4–5 |
| Infinite symbolic limit | A finite prefix of length `m` has error at most `(3/4)(9/16)^m`; the limit is jointly continuous in the sequence and `s`, and is coordinatewise monotone. | Lemma 2.1(2),(4), pp. 4–6 |
| Resolvent identity | For the explicitly defined finite caterpillar, `sI-A` is positive definite and its root inverse entry equals the finite continued fraction. | Lemma 2.1(3), pp. 4–5 |
| Symbolic overlap | `Ξ_(14∞)(s)-Ξ_(5∞)(s)>25/84>1/s`, and appending `(d+1)5∞` gives at most the value from appending `d14∞`, uniformly in the existing prefix and in `s`. | Lemma 2.1(5), pp. 4–6 |
| Four-graph stability | The actual simple four-graphs satisfy `δ ≤ 18D₀` and `‖w‖² ≤ 144D₀`, together with the displayed identities in paired products. | Claim 2.3, pp. 8–9 |
| Exact weighted optimizer | With `Q=γI-νA+2β_q e₀e₀ᵀ`, complete the square at `u=β_q Q⁻¹e₀`, prove nonnegative coordinates and `Σ√u_i<1`, and realize `u` by vertex weights using four reserve indices. This proves the maximum is `μ₁+μ₂+γ+β_q² Ξ/(ν+2β_q Ξ)`. | Proposition 2.2, pp. 8–10 |
| Cyclic stability | Prove the two explicit three-graph identities and their squared-deviation bounds; the cyclic estimate `Σx_i≥1/2`, `Σx_i(1-x_(i+1))²<1/8` implies every `x_i≥1/2`. | Lemma 2.4 and proof of Proposition 2.5, pp. 10–12 |
| Maximizer localization | At every total-weight-10 maximizer, `t_ℓ=1-η`, `S=3+η`, `Y=1+3η`, `u₁+u₂=1+η`, with `0<η<10⁻³`, `Δ,η<288q/n⁴`, and the stated coordinate estimates. | Claims 2.6–2.7, pp. 12–15 |
| Uniform finite-template error | For every finite caterpillar and `n≥2q`, `0≤λ(H_(n,T))/α₁₀-1-Ψ_T(1)/(4⁵n⁴)≤q/(4000n⁵)`; also every maximizing fourfold product gives a coefficient in `[399/400,401/400]`. | Proposition 2.5, pp. 11–15 |
| Common compact maximum | Define the explicit compact set `Ω_n` independent of the caterpillar; prove both directions of the equality between the graph maximum and `max_(Ω_n)(P_base+u₁u₂(SY/(12n))⁴Ψ_T(β))`. | Proof of Theorem 1.2, p. 16 |
| Fixed-`n` interval | Uniform convergence of the polynomial maxima and the symbolic overlap imply the image of `Φ_n` is exactly `[Φ_n(5∞),Φ_n(14∞)]`. | Claim 3.1, pp. 16–17 |
| Endpoint assembly | The two asymptotic constants `b_-<b_+` yield overlap for consecutive sufficiently large `n`; the intervals tend to `1`. Together with the single-edge value this gives a relative endpoint interval of finite-template limits. | Proof of Theorem 1.2, p. 17 |
| Collision witness | Give the actual finite ten-graphs the common 15-label auxiliary graph of maximum degree 3. | Present draft, Appendix A |

The continued-fraction scalar units have now been proved in
`EndpointCFBounds.lean`, `EndpointCF.lean`, `EndpointCFContinuity.lean`, and
`EndpointCFOverlap.lean`. These include the actual infinite supremum and
its convergence, the uniform error `(3/4)(9/16)^m`, joint continuity,
the exact prefix recursion, monotonicity, the strict constant-sequence gap,
and all adjacent-prefix overlap inequalities. No formula for an unproved
limit is assumed. `EndpointSymbolicCover.lean` proves the generic symbolic
interval-covering argument from monotonicity, branch overlap, and vanishing
cylinder widths, and applies it to the actual continued-fraction function.
Its compactness argument constructs a sequence in the intersection of the
nested finite-prefix choices. The key declarations in these files have
been checked to depend only on Lean's standard logical axioms
`propext`, `Classical.choice`, and `Quot.sound`.

`EndpointIntervalAssembly.lean` proves the other purely analytic end of the
argument: explicit bounds
`|f_n - (1+a/n^4)| <= C/n^5` give `n^4(f_n-1) -> a`; if `0<a<b`, the two
endpoint sequences have consecutive overlapping intervals for all large
`n`. Their union together with `1` contains `[1,1+epsilon]` for some positive
`epsilon`. This proof needs only the strict gap between the leading
coefficients, not their radical expressions. The set containing the
intervals is an actual set supplied to the theorem, and need not be closed.
The identification of the graph maxima with the common compact maximum,
and the graph-specific hypotheses required to apply these analytic results,
are separate proof units described below. These scalar proofs do not by
themselves establish the endpoint seed.

The rational-transform layer is also proved independently in
`EndpointPsi.lean`. For positive `nu`, nonnegative `beta`, and nonnegative
arguments, the exact difference formula gives monotonicity and the
Lipschitz bound with coefficient `beta^2/nu`. Consequently the proved finite
continued-fraction error, all prefix-overlap inequalities, and the strict
constant-sequence gap pass to the actual expression
`mu1 + mu2 + gamma + beta^2*xi/(nu+2*beta*xi)`. Joint continuity is proved
with its denominator explicitly nonzero. `EndpointCompactMaximum.lean`
proves attainment and continuity of literal maxima over a common compact
domain, together with the inequality transferring a common uniform scalar
error to the two maxima.

`EndpointPhi.lean` now assembles that analytic layer on a common compact
domain. Its `PhiData` contains actual continuous coefficient functions and
the explicit positivity and parameter-interval conditions. The resulting
`phi` and `finitePhi` are literal suprema, with proved attainment. Their
uniform approximation, monotonicity, adjacent symbolic overlap, and full
interval image are theorems, rather than fields of the data. The key
attainment, uniform-limit, and interval-image declarations have been audited
with only the standard three logical axioms. `EndpointPhiLimits.lean`
passes explicit finite-template error bounds to the proved limits and
translates scaled finite-value approximations into membership of the
corresponding scaled interval in the closure. An eventual-membership version
allows finite graph representations to begin at positive prefix length;
it makes no graph claim at prefix length zero. The identification with
actual graph weightings is not silently built into `PhiData`.

The source's actual repeated-list coefficients are connected in
`EndpointCoefficientTopology.lean` and `EndpointCoefficientAnalysis.lean`.
The full coefficient cube is compact and nonempty; all five block sums are
continuous. Its finite weighted expressions converge uniformly over both
the sequence and the whole cube, with error at most
`(1/8192)(3/4)(9/16)^m`. The coefficient-to-maximum data constructor supplies
the scalar positivity and parameter bounds from the actual cube. Large
block sums remain symbolic: their generic composition lemmas are proved
before specialization, and local transparency settings prevent the
elaborator from unfolding billion-element finite enumerators.

`EndpointNumerical.lean` proves the exact eta and error margins in the
localization argument. The deduction `eta<1/1000` uses the explicit
factorization of `(1+eta)^10-1024*eta` by `eta-1`; the amplification bound
uses the positive-coefficient polynomial for the quotient by eta. The
remaining estimates include both Cauchy constants, absorption of the
fifth- and eighth-order remainders, and conversion of the squared-deviation
bound to the stated coordinate tolerance. `EndpointProductEstimates.lean`
proves the near-one four-product tolerance and the square-root feedback and
completion-of-square bounds. `EndpointProductCaps.lean` supplies the scalar
four-product cap and finite fourth-power sum inequality. These numerical
steps feed the actual graph stationarity and localization arguments in
`EndpointTenEuler.lean`, `EndpointTenLocalization.lean`, and
`EndpointTenEstimates.lean`. `EndpointSeedEstimates.lean` discharges all
remaining graph inputs for the specified finite caterpillar templates.

`EndpointOmega.lean` and `EndpointOmegaPoint.lean` define the source's common
outside-coordinate domain and prove its compactness and nonemptiness.
The coefficient constraints are written as equivalent polynomial
inequalities after multiplication by `S^4`, with `S>=2` proving the
equivalence to the required coefficient cube. Thus closedness does not
silently extend a quotient through `S=0`. The explicit uniform test weighting
lies in this domain, and the domain is independent of the caterpillar prefix.

`EndpointOmegaPhi.lean` specializes all common-maximum analysis to this
actual domain. It proves attainment, uniform finite-prefix convergence,
the exact symbolic interval image, and the lower bound from the explicit
uniform test point. `EndpointOmegaGraphMaximum.lean` proves both directions
of the equality between the finite common maximum and the actual graph
Lagrangian divided by `alpha 10`. One direction uses localization of an
actual graph maximizer and the proved auxiliary upper bound; the other
uses an actual auxiliary attaining weighting at an attained common maximum.
Its only hypothesis is the explicit maximizer localization statement; the
maximum identity itself is proved. Both modules have compiled successfully.

`EndpointSeedAssembly.lean` connects those maxima to the actual collision
class. For each fixed `n>=2q`, positive prefix lengths give actual finite
templates with common bounds `(15,3)`; their convergent maxima put the
whole fixed-`n` symbolic interval in that same closure. The actual finite
template error bounds pass to the infinite maxima, and the strict gap
between the two constant symbolic sequences supplies the distinct leading
coefficients needed by the consecutive-interval argument. The single-edge
value supplies the limiting endpoint. The checked theorem
`endpointSeed_of_actual_estimates` therefore proves `EndpointSeed` from
exactly the two actual-template statements: maximizer localization and the
explicit error `q/(4000n^5)`. All finite-graph uses have positive prefix
length; the finitely many unused small values of `n` are given an irrelevant
constant extension before taking limits.

Finally, `EndpointSeed.lean` applies that assembly theorem to the proved
actual-template localization and error bounds. Its theorem `endpoint_seed`
has no mathematical hypotheses. The final axiom audit of `endpoint_seed`,
the actual graph/common-maximum identity, and the endpoint assembly reports
only `propext`, `Classical.choice`, and `Quot.sound`. Thus `EndpointSeed` is
proved within the project. The ordinary transfer is discharged independently
by the finite construction described in the next section.

First-order optimality in Claim 2.7 is implemented by the actual
`groupScale` perturbation in `EndpointStationarity.lean`. For a weighting
of total mass `r` and a selected group of mass `S`, multiply the selected
coordinates by `1+t*(r-S)` and the other coordinates by `1-t*S`.
The total remains exactly `r`; both factors are positive for `t` near zero,
and coordinates which were zero remain zero. For an edge family with
exactly `d` vertices in the group, its polynomial is multiplied by
`(1+t*(r-S))^d*(1-t*S)^(r-d)`. Differentiating this actual feasible variation
at a maximum gives the group Euler equation. No positive-interior or
Lagrange-multiplier assumption is needed. `EndpointTenEuler.lean` applies
this identity to the actual base and added edge families and derives
`S=3+eta`, `Y=1+3*eta`, `U=1+eta`, and `t_i=1-eta`.
The asymptotic comparison uses the explicit error `q/(4000n⁵)` from
Proposition 2.5 throughout.

The final endpoint interface exposes approximation by the **actual finite
templates with a common collision witness**. Its mathematical content is:
there exists `ε>0` such that for every `x ∈ [α₁₀,(1+ε)α₁₀]` and every `δ>0`
there are `n` and a finite caterpillar prefix `T` with
`|λ(H_(n,T))-x|<δ`, and `H_(n,T)` has `BC(10,15,3)`.

## Ordinary transfer: independently proved finite construction

The required statement, quoted in the main draft as Theorem 2.10 of
arXiv:2607.06518v1, is that the explicit same-uniformity map

`Upsilon_r(b) = ((r-1)/(r-b))^(r-1)`

preserves the spectrum of densities of individual forbidden `r`-graphs
for every `r>=3`.
The project now proves this statement by an explicit finite construction.
`OrdinaryTransfer.lean` has compiled successfully and exports
`ordinary_transfer : OrdinaryTransfer`, with no mathematical hypotheses.
The missing external full text is therefore no longer a gap in the
mathematical inputs to the formalization.

### Actual construction and the two bounds

For `r>=2` and a finite `r`-graph `F`, the constructed graph `ordinaryTree F` has a
root copy of `F` and, for each root vertex `v`, one child copy of `F`.
For each vertex `w` in that child copy, add an edge containing `v`, `w`,
and `r-2` further vertices private to that parent–child pair. These are
literal finite simple hypergraphs. The root copy also proves that the new
graph has an edge whenever `F` does.

For the **lower bound**, let `G` avoid homomorphisms from `F` and let `C`
be a finite complete `(r-1)`-graph. The actual target `thetaGraph G C`
has one distinguished apex. If a homomorphism of `ordinaryTree F` into
this target sends no root-copy vertex to the apex, the root copy projects
to a homomorphism `F -> G`. Otherwise, choose a root vertex sent to the
apex. Each joining edge forces every vertex of its child copy to avoid
the apex, so that child copy projects to `F -> G`. Both cases contradict
the choice of `G`. The proved exact target identity gives

`lambda(thetaGraph G C) = theta r (lambda G) (lambda C)`.

The ordinary density–homomorphism-avoiding Lagrangian identity supplies
actual finite nonempty `G` whose Lagrangians approach `pi(F)`. Uniform
weights and the falling-factorial limit prove that the Lagrangians of
finite complete `C` approach one. Joint continuity of the actual maximum
`theta`, followed by the proved identity
`theta r b 1 = Upsilon_r(b)` for `0<=b<=1`, yields
`Upsilon_r(pi(F)) <= pi(ordinaryTree F)`. The zero-density case is included:
the avoiding approximants may be empty-edge graphs on nonempty vertex sets.

For the **upper bound**, the actual edge-count decomposition outside a
vertex proves that if deleting that vertex leaves Lagrangian at most `b`,
the original graph has Lagrangian at most `theta r b 1`.
Consequently, in a host with Lagrangian greater than `Upsilon_r(pi(F))`,
every single-vertex deletion still has Lagrangian greater than `pi(F)`.
Restricting to an actual minimal optimal support preserves the Lagrangian
and makes the host two-covered. The contrapositive of the proved bound
`lambda(G)<=pi(F)` for homomorphism-avoiding `G` then provides a root copy
of `F` and, for each root image, a child copy avoiding that image.
The two-covered property supplies the joining edges between
each distinct parent and child image; their private auxiliary vertices
can be assigned independently. This constructs a homomorphism of
`ordinaryTree F` into every such host. Taking the supremum over avoiding
hosts proves the reverse density inequality.

The resulting exact theorem is

`ordinaryTree_turanDensity_eq_upsilon F hF :`
`(ordinaryTree F).turanDensity = upsilon r F.turanDensity`,

with the code written as `r=s+2`. The final spectrum-membership statement
follows by using this actual finite forbidden graph.

| Proof unit | Checked modules |
| --- | --- |
| Actual root, child, and private joining-edge construction | `OrdinaryTreeConstruction.lean` |
| Avoidance of every one-apex transfer target | `OrdinaryTreeHom.lean` |
| Vertex deletion bound and actual minimal optimal support | `OrdinaryTransferDeletion.lean` |
| Upper bound for all finite avoiding hosts, then for ordinary density | `OrdinaryTransferUpper.lean` |
| Nonempty avoiding approximants, complete-graph limit, and scalar limit assembly | `OrdinaryTransferScalars.lean` |
| Lower bound from actual finite transfer targets | `OrdinaryTransferLower.lean` |
| Exact ordinary density identity and `ordinary_transfer` | `OrdinaryTransfer.lean` |

The scalar identity, the nonempty avoiding-template sequence, the numerical
lower-bound assembly, and the actual tree lower bound have also been audited
to depend only on `propext`, `Classical.choice`, and `Quot.sound`.

### External-source access record

This is an independent proof of the transfer statement needed by the draft.
It is not a claim that the cited paper's proof was obtained or checked.

The official arXiv abstract and the authors' publication lists confirm the
paper title, authors, and the presence of an ordinary-density branch:

- <https://arxiv.org/abs/2607.06518>
- <https://www.ibs.re.kr/ecopro/hongliu/publications/>

The full primary text has not been retrieved. Direct official PDF/HTML
requests returned access errors, and searches located citations to the
paper rather than its full text. Additional retrieval checks included the
official `/src/2607.06518v1` and
`/e-print/2607.06518v1` endpoints, the v2 PDF/HTML endpoints, the authors'
publication pages, and filenames across the existing workspace. These did
not supply the proof. Thus the precise correspondence with that paper's
construction and proof remains unverified. No statement from its unavailable
proof is an assumption of the Lean result above.

## Avoiding the general family-spectrum closedness theorem

For the final equality in this project, general closedness of the family
spectrum is unnecessary.  After the closed single-forbidden spectrum has
been proved to contain the entire interval, approach each interior target
from below by single-forbidden densities, then by finite Lagrangians using
the ordinary-density homomorphism formula.  The forbidden family consisting
of all graphs with Lagrangian strictly larger than the target realizes that
target.  The left endpoint uses the single-edge template.  This replacement
uses Lagrangian monotonicity, finite blow-ups, and the ordinary-density bridge,
and does not use a hypergraph removal lemma.

This is a local replacement of the final comparison with the family spectrum;
it does not alter the principal construction in the present paper.

## Elementary presentations of two scalar steps

`SingleTuran/ProductBounds.lean` replaces the logarithmic estimate in the
dominant-factor argument by the finite product inequality

`(∏ᵢ (1-uᵢ)) (1+Σᵢuᵢ) ≤ 1`, for `0≤uᵢ≤1`.

This is proved by induction: adding one factor decreases the product by a
nonnegative quantity. If the natural-valued total `Σaᵢ` were at least `M+1`,
the assumed product lower bound would imply

`(1-2M/r)(1+2(M+1)/r) ≤ 1`.

But its left side is `1+2(r-2M²-2M)/r²>1` under exactly the manuscript's
threshold `r>2M²+2M`. Thus the same conclusion `Σaᵢ≤M` follows without
introducing exponential or logarithmic estimates.

The binomial–Poisson maximum argument uses another finite-sum observation.
For a finite permitted-count set `E` with `k=max E`, every binomial term
with count `j∈E` is nonincreasing on `p∈[k/r,1]`. Consequently a maximum
can be attained with mean `rp≤k` once `r≥k+1`. All maximizing means
therefore lie in the fixed compact interval `[0,k]`. Compact subsequences,
the variable-parameter binomial–Poisson limit, and the comparison with
each fixed mean prove convergence of the actual maxima. This proves the
same Lemma 7.1 and removes the need to formalize the Chebyshev tail argument.
The variable-parameter limit proof is adapted, with attribution, from
mathlib's pinned `PoissonLimitThm.lean`; its analysis dependencies are used
directly rather than importing measure-valued distributions.

For the residue-profile choice, the exact Fourier identity and its limit
`sum of residue masses → number of residues / modulus` are enough. The
particular quantitative constant `7 exp(-γt)` is not used. First choose a
large-mean cutoff from the qualitative residue limits. Then choose the lower
integer cutoff so that the first-moment bound controls all smaller means.
This one lower cutoff controls both erosions for **every** upper cutoff.
Only after that choice, discard the fixed finite low-count prefix, choose a
fixed large mean, and approximate the residue series by a fixed finite upper
window. Finally apply the binomial–Poisson maximum limit as `r→∞`.
This order makes explicit that the finite count set and all its coefficient
graphs are fixed before the uniformity is taken sufficiently large.

The finite multiplicative mesh is represented by the property that for every
`x` in its half-open span there is a mesh value `y` with `x<y≤(3/2)x`.
Sorting the finite set gives precisely the consecutive-ratio statement.
For the union of a mesh with its `p`-scaled copy, it is enough that the old
left endpoint `a` satisfies `a≤(3/2)p`; literal overlap of the spans is not
needed. Here `alpha_s≤1/2` and `p_(s+1)>1/3` verify this for every step,
including the first three-uniform step. Thus one recurrence proves the
whole mesh statement without a separate span case.

To replace the finitely many closure values by actual finite Lagrangians,
the first coordinate is constrained to the singleton `{alpha_s}` and every
other coordinate to the actual value set. The original vector lies in the
closure of this finite product. Strict order, a terminal value above the
fixed target, and ratios strictly below `31/20` form an open neighborhood
of that vector. Intersecting this neighborhood with the product selects all
the actual graphs at once, with the first value exactly fixed. This proves
the finite approximation step without introducing an unspecified common
error tolerance or weakening its quantifier order.

The initial anchor intervals need only a positive endpoint independent of
the ambient uniformity. The checked scalar argument uses
`delta = 3*(1/3)^d` in place of `3*exp(-d)`. The elementary ratio bound
`p_s>1/3` both makes consecutive intervals overlap and gives
`alpha_r/alpha_(r-d)≥(1/3)^d` by a finite induction whenever `r>d`.
The resulting endpoint is weaker numerically and is sufficient for every
later use of the initial interval.

For the final profile assembly, a common positive lower coefficient can be
chosen before the count set: use `min(delta,beta)/2` for the separated
profile, or `1/4` for the even profile, and take the count cutoff so large
that every relevant `alpha_d` lies below it. This replaces the draft's
finite maximum of the `alpha_d` by a convenient common upper bound. The
bound `kappa_r(J)≤1` guarantees overlap with the previously covered
interval. For the even profile, the exact rational choices
`sigma=83/250` and `rho=333/1000` satisfy
`50000/150849<sigma<rho<1/3`; the fixed profile then gives the upper
endpoint `37/100` with strict margins against both erosions.
