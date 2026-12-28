import PrescribedLp.Boundary
import PrescribedLp.GuanEnd
import PrescribedLp.Extrema
import PrescribedLp.Resolvent
import PrescribedLp.DegreeDomain
import PrescribedLp.Fredholm
import PrescribedLp.SphereEstimates
import PrescribedLp.ChristoffelMinkowski
import PrescribedLp.LargestRadius
import PrescribedLp.AuxiliaryDependence
import PrescribedLp.Equation31
import PrescribedLp.Equation32
import PrescribedLp.ApproximationHigher

/-!
# Prescribed Lp curvature problem

Yingxiang Hu and Mohammad N. Ivaki, Advances in Mathematics 442 (2024), 109566.

* `PrescribedLp.theorem_1_1` is the existence theorem for positive even data.
* `PrescribedLp.theorem_1_1_boundary` states (1.1) at every boundary point.
* `PrescribedLp.guan_guan` proves the theorem quoted on p. 2 separately.
* `PrescribedLp.lemma_2_1`, `PrescribedLp.lemma_2_2`,
  `PrescribedLp.proposition_2_3`, `PrescribedLp.remark_2_4` and
  `PrescribedLp.theorem_2_5` are the estimates on the sphere.
* `PrescribedLp.christoffel_minkowski_estimate` proves the application on p. 3.
* `PrescribedLp.theorem_3_3_sphere` proves existence and uniqueness for (3.2).
* `PrescribedLp.theorem_3_3_sphere_uniform` includes the dependence on both data.
* `PrescribedLp.Spherical.linearized_3_3` constructs the isomorphisms on p. 10.
* `PrescribedLp.Spherical.Problem.degree_four` computes the degree in §3.

See the README for the correspondence with the journal article.
-/
