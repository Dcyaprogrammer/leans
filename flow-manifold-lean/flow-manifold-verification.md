# Lean verification of the flow-manifold argument

**Scope**  ·  *When Does Flow Matching Improve Manifold Adherence?*  ·  Sections 2–5 and Appendices A–B

Lean checked the scalar spectral mechanism, a conditional vector comparison, and a concrete specialization connecting the ODE gain to the equal-error claim. The derivation from a raw demonstration dataset and the full almost-sure training theorem remain open. All errors here are expected **squared** errors, with the gap defined as regression minus flow.

## The most direct verified result

Read `Scalar.ode_crossing` first. Fix a demonstrated correction $v$ with $|v|\le h$. For a centered, unit-second-moment disturbance $G$, put $z=v+\sigma G$ and $c=\operatorname{sat}_h(z)$. The fixed normal axis is exactly aligned with the measured residual direction. Write $g=g(\lambda)$ and $\rho=\rho(\lambda)$ for the fitted continuous-time gains at any $\lambda\ge 0$. Let $F>0$ be the extra tangential error of the flow policy.

The two scalar functions checked in the proof are

$$
\begin{aligned}
\Delta_{\rm off}(\sigma)
  &=\mathbb E[z^2-(gz)^2]-\rho^2,\\
\Delta_{\rm tot}(\sigma)
  &=\mathbb E[(z-c)^2-(gz-c)^2]-\rho^2-F.
\end{aligned}
$$

The variance term already averages over the independent sampler seed. From the disturbance moments and the proved gain bounds, Lean establishes

$$
\exists\,\sigma_*>0,\qquad
\Delta_{\rm tot}(\sigma_*)=0
\quad\text{and}\quad
\Delta_{\rm off}(\sigma_*)>0 .
$$

The underlying theorem `Scalar.crossing` proves more for any $|k|<1$. It derives the exact normal gap $(v^2+\sigma^2)(1-k^2)-\rho^2$ and proves $\Delta_{\rm off}\ge F$ at **every** nonnegative total-error root. It constructs the design and rollout internally. No crossing, sign of the off-manifold gap, or location of a root is an input. The scalar argument works with any integrable disturbance with integrable square satisfying the two moments. It does not require a Gaussian tail calculation.

This specialization isolates the tracking comparison at a fixed start given the fitted gains. It does not train a policy from a single demonstration. The supplied $\lambda$ is a variance from the fitting problem. Exact alignment is a special case, and the general result below allows tilt.

## The vector statement and its boundary

`Evaluation.equal_error` uses real inner product spaces, integrals over a probability space, and a query-dependent linear map $Q$. It proves the sufficient large-disturbance threshold, existence of a positive total-error root, and the following lower bound at every nonnegative root. Here $\nu_\perp$ is the normal sampling cost.

$$
\Delta_{\rm off}(\sigma_*)\ \ge\
F-\eta\left(C_0+C_1\frac{F+\nu_\perp}{B}\right)>0 .
$$

The strict sign uses the chapter's small-tilt condition. Lean derives the reference gap, the saturation correction and its sign, continuity of the total gap by dominated convergence, the crossing by the intermediate value theorem, and the transfer from the fixed to the measured projector. The measured score need not be continuous.

Three records make the interface explicit.

| Record | Inputs supplied to the proof |
|---|---|
| `Design` | $A_0,B,F,\nu_\perp,\eta,C_0,C_1$, their sign conditions, $A_0\ge-\nu_\perp$ and the small-tilt inequality. |
| `Rollout` | Random $v,G,w,m$ with $m$ representing $Mw$, support, contraction, measurability and integrability. For $\beta=\|w\|^2-\|m\|^2$, the moment inputs are $\mathbb E[v^2\beta]=A_0+\nu_\perp$, $\mathbb E[vG\beta]=0$, $\mathbb E[G^2\beta]=B$. |
| `Evaluation` | Policy actions and linear maps satisfying the orthogonal-projector energy identities and the operator-norm tilt bound. The reference action gap equals $\mathbb E[z^2\beta]-\nu_\perp$, and the combined action energy equals $C_0+C_1\sigma^2$. Integrability is explicit. |

In particular, the identities linking actual policy samples to the reference moments are hypotheses in the vector result. The code does not infer them from an implementation of training, the sampler, or the nearest-neighbor rule.

## Map to the chapter

All names below are in the `FlowProof` namespace.

| Chapter | Machine-checked content | Entry points |
|---|---|---|
| Proposition 1 | Euler cancellation at every step for arbitrary linear feedback once the fitted forcing is given | `free_cancel` |
| Theorem 1, equations (9)–(11) | Exact integration of the scalar objective, completion of squares, and uniqueness of optimal feedback. At zero variance the state coefficient is unidentifiable in the scalar loss. | `risk_eq`, `excess`, `optimum`, `fluctuation` |
| Theorem 1, quadratic features | Orthogonality and a strict risk increase for continuous nonzero perturbations satisfying the stated inner-product moments | `Feature.mixed`, `Feature.orthogonal`, `Feature.pythagoras`, `Feature.strict_optimal` |
| Equation (12) and Appendix A | Existence of the scalar ODE solution and endpoint for every solution. Differentiation under the integral, the boundary correction, polynomial identity, positive derivative, strict ordering, range and limits of both gains | `Gain.path_solves`, `Gain.terminal`, `Gain.certificate`, `Gain.g_strict`, `Gain.rho_strict`, `Gain.g_range`, `Gain.g_limit` |
| Theorem 2, equations (21)–(25) | Tracking identity, moment expansion, continuity, projector transfer, threshold and all-root margin under the records above | `Rollout.identity`, `Rollout.total_cont`, `projector_transfer`, `Design.separation`, `Evaluation.equal_error` |
| Lemma 3 and Theorem 3 | Deterministic implication from uniform estimates to eventual crossings and a shared positive margin on a fixed bracket. The two leading-order comparisons include an explicit remainder. | `margin_transfer`, `Rollout.persistence`, `thresholds` |
| Section 5 | Matched-energy inequality from the directional energy bounds | `matched_energy` |
| Appendix B | Exact Euler recursion and the one- and nine-step values at zero variance. Positive noise multiplier at all nonnegative variances for uniform grids with more than four steps | `response_eq`, `one_amplifies`, `nine_exact`, `nine_conditions`, `noise_pos` |

The Appendix A proof combines the two integration-by-parts terms into a single boundary derivative. The coefficient certificate uses $x=t$ and $y=1-t$ in a homogeneous polynomial, so it avoids division by $1-t$ at the endpoint. Lean checks the polynomial identity and the sign separately.

## Remaining mathematical work

1. Connect the exact sign-symmetric training design to the abstract feature moments in a concrete $L^2$ space. Prove that the square-activation MLP realizes the full quadratic class and that zero training norm implies the required off-support identity. Matrix diagonalization and the full multivariate sampler law remain outside this formalization.
2. Construct the actual nearest-neighbor span and derive the projector and sample-moment assumptions from the control environment. The scalar comparison assumes alignment, and the vector comparison assumes a uniform bound on tilt.
3. Prove the empirical-fit convergence and nearest-neighbor alignment estimates of Lemmas 1–2. The pathwise transfer theorem takes the estimates as inputs. It supplies no independent proof of the almost-sure claim in Theorem 3. The general Euler discretization rates and the remaining diagnostics are also outside this check.

## Verification record

The source package contains the proof files, Lean and mathlib version pins, reproduction instructions, a clean-build script, the axiom audit and the raw verifier output. The project uses Lean 4.19.0 and mathlib v4.19.0. The audit inspects each public theorem's transitive axiom dependencies. Ordinary mathematical hypotheses remain visible in the theorem statements and records even when the axiom audit passes.

**Result — passed twice.** All 13 proof modules and the aggregate import compiled with warnings treated as errors. All 76 public theorems passed the dependency audit. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. No project source contains a proof placeholder or a custom axiom.

Both runs used the same local mathlib v4.19.0 dependencies. One used a direct Lean search path, and a separate copy ran the provided script through Lake with an offline path manifest. Lake reported the expected git-to-local source-kind warning for that temporary manifest. The Lean output and axiom lists were identical. The portable package uses the git dependency pin. Fetching it on a new machine requires network access.
