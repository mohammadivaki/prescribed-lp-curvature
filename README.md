# Formalization of `doi:10.1016/j.aim.2024.109566`

> **Version formalized** · The [journal article](https://doi.org/10.1016/j.aim.2024.109566), *Advances in Mathematics* **442** (2024), 109566. Page and equation numbers refer to the 15-page journal PDF.

Lean 4 (`v4.37.0`) formalization of *Prescribed L<sub>p</sub> curvature problem* by Yingxiang Hu and Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Prescribed L<sub>p</sub> curvature problem*
- **Authors** · Yingxiang Hu and Mohammad N. Ivaki
- **Source** · *Advances in Mathematics* **442** (2024), 109566 · [DOI 10.1016/j.aim.2024.109566](https://doi.org/10.1016/j.aim.2024.109566)
- **Copyright of the journal article** · © 2024 Yingxiang Hu and Mohammad N. Ivaki. Published by Elsevier Inc.
- **Source paper license** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Disclaimer of warranties** · [Section 5 of CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5) applies to the material distributed under that license.
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The [source correspondence](#source-correspondence) describes the proofs. The [formalization notes](#formalization-notes) explain the correction to the proof of Lemma 2.1, the dependence of the constant in Theorem 3.3 and the choice of the open set in §3.
- **Formalization license** · The repository specifies no separate license for the original Lean code. The PaperLib and TauCeti adaptations are under the [Apache License 2.0](LICENSES/Apache-2.0.txt).

<details>
<summary>Lean sources and credits</summary>

- [EKInterior.lean](PrescribedLp/EKInterior.lean) adapts [EvansKrylovInterior](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Analysis/PDE/MongeAmpere/Sb/EvansKrylovInterior.lean) to concave operators with uniformly elliptic supporting planes. © 2026 The PaperLib contributors.
- [UniformSequence.lean](PrescribedLp/UniformSequence.lean) adapts [ContinuousMap.hasFDerivAt_of_apply](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Calculus/ContinuousMap/Basic.lean#L258) to a dense set. © 2026 The Tau Ceti contributors.
- The first two radial derivative identities in [Rays.lean](PrescribedLp/Rays.lean) follow the [Christoffel–Minkowski flows formalization](https://github.com/mohammadivaki/christoffel-minkowski-flows/blob/e518bbe000a462e6dac9d06202b9f852d061632e/ChristoffelMinkowski/ZhangSchauderHom.lean#L30).

</details>

## Architecture

[**Theorem 1.1**](PrescribedLp/Existence.lean) · Let $1\leq k<n$, $1<p<k+1$ and $\ell\geq 2$. For every positive even $f\in C^\ell(\mathbb{S}^n)$, there exists an origin-symmetric strictly convex hypersurface with support function $s$ satisfying

$$
f s^{p-1} S_k=1.
$$

The [hypersurface](PrescribedLp/Boundary.lean) is of class $C^{\ell+1,\alpha}$ for every $0<\alpha<1$. Here $S_k$ is the unnormalized elementary symmetric function of the principal curvatures.

- [**§2**](PrescribedLp/SphereEstimates.lean) · The touching ellipse and the gradient estimate yield the bounds on the support function and the principal radii. The [higher-order estimates](PrescribedLp/Theorem25.lean) follow from the Evans–Krylov and Schauder estimates.
- [**§3**](PrescribedLp/HighContinuation.lean) · The method of continuity yields a unique solution to (3.2). The [Leray–Schauder degree](PrescribedLp/IndexFour.lean) is $-1$ throughout the homotopy.

[PrescribedLp.lean](PrescribedLp.lean) imports the project. The [project metadata](formalization.yaml) lists the main declarations.

## Source Correspondence

The declarations below belong to the namespace `PrescribedLp`.

<details>
<summary>§1 · Theorem 1.1 and the theorem of Guan and Guan, pp. 1–3</summary>

- [Theorem 1.1](PrescribedLp/Existence.lean) · `theorem_1_1` starts with a function on the round sphere. For smooth data, `theorem_1_1_smooth` proves smoothness of the support function and of the boundary.
- [(1.1)](PrescribedLp/Boundary.lean) · `theorem_1_1_boundary` expresses $s(x)$ as $\langle z,x\rangle$ at the boundary point $z$ with outer unit normal $x$. The [principal curvatures](PrescribedLp/GradientShape.lean) are the eigenvalues of the tangential derivative of the Gauss map.
- [Guan and Guan, cited on p. 2](PrescribedLp/GuanEnd.lean) · `guan_guan` proves $S_k=f$ for positive even $C^{\ell,1}$ data, $\ell\geq 1$. The proof is additional. For $p=1+kc$, we restrict the [degree argument](PrescribedLp/GuanBarrier.lean) to a set bounded in $C^2$. The [curvature bounds](PrescribedLp/GuanEst.lean) are uniform as $c\to 0$. We [pass to the limit](PrescribedLp/GuanLimit.lean) with datum $1/f$ in (1.1). The proof of Theorem 1.1 is independent of `guan_guan`.

</details>

<details>
<summary>§2 · The a priori estimates, pp. 3–8</summary>

- [(2.1)](PrescribedLp/Elementary.lean), [(2.2) and (2.3)](PrescribedLp/Extrema.lean) · `eq_1_1_iff_2_1` follows from $S_k=\sigma_{n-k}/\sigma_n$. We [recover the hypersurface](PrescribedLp/Round.lean) from the gradient of the homogeneous extension of $s$ of degree one.
- [Lemma 2.1](PrescribedLp/LargestRadius.lean) · In `lemma_2_1`, we [project](PrescribedLp/Projection.lean) onto the $x_1x_2$-plane, fix the horizontal semiaxis at $R/(4\sqrt{n+1})$ and increase the vertical semiaxis from $r/4$ until [first contact](PrescribedLp/EllipseContact.lean#L120). The [tangent comparison](PrescribedLp/EllipseRadius.lean#L34-L38) yields $\sin^2\theta\geq 3/4$. See [Note 1](#1-the-constant-in-lemma-21).
- [Lemma 2.2](PrescribedLp/SphereEstimates.lean#L19) · For $0<\gamma<2(p-1)/k$, `lemma_2_2` holds with the same constant in every dimension $n>k$. Put $a=p-1-k\gamma/2>0$. For sufficiently large $\beta$, the quadratic $at^2+st(\log f)_1$ is increasing for $t\geq s\sqrt{\beta/2}$. Thus we may substitute the lower bound for $s_1$ on p. 6. In Lean we apply [Young’s inequality](PrescribedLp/Gradient.lean#L118-L143) to $ss_1(\log f)_1$.
- [Proposition 2.3](PrescribedLp/SphereEstimates.lean) · In the [trace estimate](PrescribedLp/TraceEstimate.lean) we take $\gamma=(p-1)/k<1$ to bound $s^{\gamma-1}$ by $r^{\gamma-1}$, where $r=\min s$. The [Newton–Maclaurin inequality](PrescribedLp/Maclaurin.lean) yields the lower bound on the principal radii.
- [Remark 2.4](PrescribedLp/Remark24.lean) · `remark_2_4` proves the support function and $C^2$ bounds for normalized, positive, symmetric, concave functions homogeneous of degree one. The [application on p. 3](PrescribedLp/ChristoffelMinkowski.lean) concerns the even $L_p$ Christoffel–Minkowski problem.
- [Theorem 2.5](PrescribedLp/Theorem25.lean) · `theorem_2_5` proves the uniform $C^{\ell+1,\alpha}$ estimate. We apply the [Evans–Krylov estimate](PrescribedLp/EKApplications.lean) on an annulus and the [Schauder estimates](PrescribedLp/LinearSchauder.lean) on spherical caps. The norms on the sphere are expressed in terms of the extension of degree zero.

</details>

<details>
<summary>§3 · The auxiliary equation and the degree argument, pp. 8–12</summary>

- [(3.1)](PrescribedLp/Equation31.lean) · `eq_3_1_constant` proves uniqueness for constant data without assuming evenness. The proof of the result cited on p. 8 follows from the [Minkowski integral formulas](PrescribedLp/Isotropic.lean).
- [(3.2)](PrescribedLp/Equation32.lean) · With the normalization in §3, the datum in (3.2) corresponding to $f$ in (1.1) is $g=(\binom{n}{k}f)^{1/k}$. For $q=1+(p-1)/k$ and $v=s$, `eq_3_2_iff_prescribed` proves the equivalence with (1.1).
- [Proposition 3.1 and Corollary 3.2](PrescribedLp/Theorem33.lean) · `proposition_3_1_corollary_3_2` bounds $s$, its reciprocal and the eigenvalues of $\nabla^2s+v\bar g$ from above and below. The [interpolation inequality](PrescribedLp/Interpolation.lean) controls the gradient.
- [Theorem 3.3](PrescribedLp/Equation32.lean) · `theorem_3_3_sphere` asserts existence and uniqueness in the admissible class. For (3.3) we prove [closedness](PrescribedLp/HighClosed.lean) by compactness and [openness](PrescribedLp/HighPath.lean) by the implicit function theorem. To compute the [Fredholm index](PrescribedLp/IndexHomotopy.lean), we join each admissible triple to $(1,1,1)$ before proving solvability along the whole path. The [linearized operators](PrescribedLp/Fredholm.lean) are isomorphisms from $C^{5,\alpha}$ to $C^{3,\alpha}$.
- [Proof of Theorem 1.1](PrescribedLp/PhiEstimates.lean) · For $v=e^w$, the map $\varphi_t(w)=\log s_t$ is compact on the [space of even functions](PrescribedLp/EquivalentNorm.lean) in $C^4$. By uniqueness for constant data, the only fixed point of $\varphi_0$ is zero.
- [(3.4)](PrescribedLp/Equation34.lean) · With $c=1/n$, the [derivative at one](PrescribedLp/Resolvent.lean) is $2n(nq-\Delta)^{-1}$. Its only eigenvalue greater than one is $2/q$, of algebraic multiplicity one. Thus the [degree](PrescribedLp/IndexFour.lean) is $-1$.
- [Approximation](PrescribedLp/ApproximationLimit.lean) · The degree argument on p. 11 starts with $C^4$ data. For $\ell=2,3$ we approximate $f$ by positive even smooth functions, pass to a limit in $C^2$ and apply [elliptic regularity](PrescribedLp/Bootstrap.lean).

</details>

## Formalization Notes

### 1. The constant in Lemma 2.1

On p. 3, the inclusion $(\pm R/\sqrt{n+1},0)\in P$ does not follow from origin symmetry. Let $(a,b)\in P$ with $a=s(e_1)>R/\sqrt{n+1}$. Since $P$ contains the disk of radius $r$ centered at the origin and $|b|\leq r$, we have $(0,-b)\in P$. By convexity, the [midpoint](PrescribedLp/EllipseContact.lean#L44-L59) $(a/2,0)$ belongs to $P$. Hence, the points $(\pm R/(2\sqrt{n+1}),0)$ lie in the interior of $P$. Continuing the proof as on p. 4 with horizontal semiaxis $R/(4\sqrt{n+1})$, we obtain the [constant](PrescribedLp/Lemma21.lean#L20-L21) $C_n=128(n+1)/\sqrt{27}$, four times the printed value.

### 2. The constant in Theorem 3.3

In Theorem 3.3 (p. 10), the constant in (3.3) also depends on positive lower bounds and $C^4$ bounds on $v$ and $f$ (for $v=1$ and $f=a^{-q}$ in (3.2), the [unique solution](PrescribedLp/AuxiliaryDependence.lean) is $s=a$ for every $a>0$). Along the homotopy in §3, $v_t$ and $f_t$ satisfy uniform positive lower bounds and uniform $C^4$ bounds, so the [estimate](PrescribedLp/Equation32.lean#L156) is uniform in $t$.

### 3. The open set in the proof of Theorem 1.1

On p. 11, the ball $\mathcal{O}$ is defined using the $C^5$ norm, whereas $\mathcal{B}=C^4_{\mathrm{even}}(\mathbb{S}^n)$. In the [Lean formalization](PrescribedLp/FourEmbedding.lean#L26), we take the [open ball](PrescribedLp/IndexFour.lean#L84-L90) $\mathcal{O}$ in the $C^4$ norm. Alternatively, one may take $\mathcal{B}=C^5_{\mathrm{even}}(\mathbb{S}^n)$ and retain the original definition of $\mathcal{O}$. In either case, the degree argument requires only $C^4$ data. For $\ell=2,3$, the conclusion follows by [approximation](PrescribedLp/ApproximationLimit.lean#L22) in view of the uniform estimates in §2.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

1. `lake exe cache get`
2. `lake build PrescribedLp`
3. `lake env lean Verify.lean`
4. `lake env lean --run Replay.lean`

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins [PaperLib](https://github.com/google-deepmind/formal-papers), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [mathlib](https://github.com/leanprover-community/mathlib4).

[Verify.lean](Verify.lean) compares the project imports with the source files, checks all 3,255 declarations in 264 modules and traces 57 proofs. A [separate check](Verify.lean#L487-L525) expands the geometric conclusion of Theorem 1.1 in terms of local defining functions and the derivative of the unit normal. The library contains 2,714 theorem declarations and 25,727 lines of Lean, including the root module. No proof contains `sorry` or `admit`. There are no custom axioms. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

[Replay.lean](Replay.lean) rechecks the project declarations in Lean’s kernel over the external imports. The command `lake env leanchecker PrescribedLp` provides an additional check.

<details>
<summary>Inspect the theorem statements and axioms in Lean</summary>

`import PrescribedLp`<br>
`open PrescribedLp`<br>
`#check theorem_1_1`<br>
`#check theorem_1_1_boundary`<br>
`#check guan_guan`<br>
`#check lemma_2_1`<br>
`#check lemma_2_2`<br>
`#check proposition_2_3`<br>
`#check remark_2_4`<br>
`#check theorem_2_5`<br>
`#check proposition_3_1_corollary_3_2`<br>
`#check eq_3_2_iff_prescribed`<br>
`#check theorem_3_3_sphere`<br>
`#check theorem_3_3_sphere_uniform`<br>
`#check theorem_3_3_counterexample`<br>
`#check Spherical.Problem.degree_four`<br>
`#print axioms theorem_1_1`<br>
`#print axioms theorem_1_1_boundary`<br>
`#print axioms guan_guan`

</details>
