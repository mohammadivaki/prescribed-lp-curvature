import PrescribedLp

/-!
Run `lake env lean Verify.lean` at the repository root.
Compare the source tree with the modules imported by `PrescribedLp`, check
every declaration in those modules and trace the principal arguments.
-/

open Lean

private def projectModules : IO (List Name) := do
  let mut result := [`PrescribedLp]
  for p in (← System.FilePath.walkDir "PrescribedLp") do
    if p.extension == some "lean" then
      let stem := String.intercalate "." (p.withExtension "").components
      result := stem.toName :: result
  return result

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (`PrescribedLp).isPrefixOf env.header.moduleNames[i.toNat]!

private partial def dependencies (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  if !inProject env n then return seen.insert n
  let some decl := env.find? n | return seen
  let mut result := seen.insert n
  for d in decl.getUsedConstantsAsSet do
    result := dependencies env d result
  return result

run_cmd do
  let env ← getEnv
  let modules ← projectModules
  for m in env.header.moduleNames do
    if (`PrescribedLp).isPrefixOf m && !modules.contains m then
      throwError "Imported project module {m} has no corresponding source"
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut used : NameSet := {}
  for m in modules do
    let some i := env.getModuleIdx? m | throwError "Source module {m} was not imported"
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe then throwError "Unsafe declaration {n}"
      -- Lean compiles a total recursive definition to a partial runtime implementation.
      -- Check the original and audit the axiom dependencies of both declarations.
      if ci.isPartial then
        let some parent := Compiler.isUnsafeRecName? n | throwError "Partial declaration {n}"
        let some original := env.find? parent | throwError "Missing definition {parent}"
        if original.isUnsafe || original.isPartial then throwError "Invalid original {parent}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        used := used.insert ax
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {n}"
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules.length} modules."
  logInfo m!"Axioms used by the library: {used.toList}"

private def proofPaths : List (Name × List Name) := [
  (`PrescribedLp.theorem_1_1, [
    `PrescribedLp.theorem_1_1_extension,
    `PrescribedLp.existence_C4,
    `PrescribedLp.existence_by_approximation,
    `PrescribedLp.fixed_regularity,
    `PrescribedLp.Prescribed.to_hypersurface,
    `PrescribedLp.Gradient.reconstruct,
    `PrescribedLp.Gradient.principal_curvatures,
    `PrescribedLp.Gradient.boundary_holder,
    `PrescribedLp.Spherical.Problem.degree_four,
    `PrescribedLp.Spherical.Problem.tilde_eq_3_4,
    `PrescribedLp.ChouWang.lemma_2_1,
    `PrescribedLp.Gradient.lemma_2_2_tangent,
    `PrescribedLp.auxiliary_exists,
    `PrescribedLp.Spherical.Elliptic.invertible,
    `PrescribedLp.Auxiliary.unit_of_smooth,
    `PrescribedLp.prescribed_iff_auxiliary,
    `PrescribedLp.theorem_2_5_radial,
    `PrescribedLp.theorem_3_3,
    `PrescribedLp.auxiliary_holder_bound,
    `PrescribedLp.Spherical.Problem.phi_compact,
    `PrescribedLp.Spherical.Problem.bound,
    `PrescribedLp.Spherical.HighSolves.implicit,
    `PrescribedLp.eq_3_3_interval,
    `PrescribedLp.Spherical.linearized_equivalence,
    `PrescribedLp.sphere_interpolation,
    `PrescribedLp.Spherical.initial_index,
    `PrescribedLp.Spherical.admissible_index,
    `PrescribedLp.Spherical.Linearizes.injective,
    `PrescribedLp.eq_3_3_select,
    `PrescribedLp.Spherical.HolderModel.compact_into]),
  (`PrescribedLp.theorem_1_1_smooth, [
    `PrescribedLp.regular_from_smooth,
    `PrescribedLp.smooth_boundary,
    `PrescribedLp.Gradient.reconstruct,
    `PrescribedLp.Spherical.Problem.degree_four]),
  (`PrescribedLp.existence_C4, [
    `PrescribedLp.Spherical.Problem.even_fixed,
    `PrescribedLp.Spherical.Problem.fixed,
    `PrescribedLp.fixed_point_uniform,
    `PrescribedLp.prescribed_iff_auxiliary]),
  (`PrescribedLp.existence_by_approximation, [
    `PrescribedLp.Approximation.smooth_sequence,
    `PrescribedLp.Trace.proposition_2_3_uniform,
    `PrescribedLp.EK.holder_prescribed,
    `PrescribedLp.annulus_selection,
    `PrescribedLp.prescribed_limit]),
  (`PrescribedLp.ChouWang.lemma_2_1, [
    `PrescribedLp.ChouWang.projection_direction,
    `PrescribedLp.ChouWang.support_point,
    `PrescribedLp.ChouWang.projection_midpoint,
    `PrescribedLp.ChouWang.projection_axis,
    `PrescribedLp.ChouWang.rectangle_in_hull,
    `PrescribedLp.ChouWang.initial_ellipse,
    `PrescribedLp.ChouWang.contact,
    `PrescribedLp.ChouWang.ellipse_angle,
    `PrescribedLp.ChouWang.ellipse_at_contact,
    `PrescribedLp.ChouWang.radius_constant]),
  (`PrescribedLp.lemma_2_2, [
    `PrescribedLp.Gradient.lemma_2_2,
    `PrescribedLp.Gradient.lemma_2_2_tangent,
    `PrescribedLp.Gradient.estimate_at_maximum]),
  (`PrescribedLp.proposition_2_3, [
    `PrescribedLp.Trace.classical_estimates,
    `PrescribedLp.Trace.estimates_from_trace,
    `PrescribedLp.Trace.trace_at_max_smooth,
    `PrescribedLp.Regularization.trace,
    `PrescribedLp.Prescribed.regularization,
    `PrescribedLp.UniformJets.moving,
    `PrescribedLp.Trace.prescribed_bounds,
    `PrescribedLp.Trace.ratio_bound,
    `PrescribedLp.ChouWang.lemma_2_1,
    `PrescribedLp.speed_diagonal_majorant,
    `PrescribedLp.Gradient.lemma_2_2_tangent,
    `PrescribedLp.Prescribed.radii_lower_bound,
    `PrescribedLp.speed_pow_dim_le_det]),
  (`PrescribedLp.remark_2_4, [
    `PrescribedLp.concave_speed_bounds,
    `PrescribedLp.ConcaveSpeed.upper_plane,
    `PrescribedLp.UpperPlane.diagonal,
    `PrescribedLp.SpeedEquation.differentiate_unit,
    `PrescribedLp.SpeedEquation.gradient_bound,
    `PrescribedLp.SpeedEquation.trace_bound,
    `PrescribedLp.Trace.laplace_bound,
    `PrescribedLp.Trace.ratio_bound,
    `PrescribedLp.ChouWang.lemma_2_1]),
  (`PrescribedLp.speed_concave, [
    `PrescribedLp.speed_support,
    `PrescribedLp.speed_euler]),
  (`PrescribedLp.Prescribed.to_speed_equation, [
    `PrescribedLp.Trace.rhs_eq]),
  (`PrescribedLp.theorem_2_5, [
    `PrescribedLp.Trace.classical_estimates,
    `PrescribedLp.Regularization.trace,
    `PrescribedLp.Uniform.Family.limit,
    `PrescribedLp.auxiliary_limit_C2,
    `PrescribedLp.Uniform.Family.bounds,
    `PrescribedLp.Uniform.Family.fixed_regular,
    `PrescribedLp.Uniform.uniform_of_sequences,
    `PrescribedLp.Spherical.Solves.implicit]),
  (`PrescribedLp.eq_3_1_constant, [
    `PrescribedLp.Auxiliary.unit_of_smooth,
    `PrescribedLp.Isotropic.minkowski_divergence,
    `PrescribedLp.Isotropic.divS_zero,
    `PrescribedLp.Isotropic.sign_divergence,
    `PrescribedLp.Isotropic.integral_tr]),
  (`PrescribedLp.proposition_3_1_corollary_3_2, [
    `PrescribedLp.auxiliary_uniform,
    `PrescribedLp.Auxiliary.height,
    `PrescribedLp.Auxiliary.corollary_3_2,
    `PrescribedLp.radii_lower,
    `PrescribedLp.Auxiliary.proposition_3_1,
    `PrescribedLp.Auxiliary.gradient_interpolation,
    `PrescribedLp.sphere_interpolation,
    `PrescribedLp.Trace.auxiliary_laplace,
    `PrescribedLp.Trace.absorb_gradient]),
  (`PrescribedLp.theorem_3_3, [
    `PrescribedLp.eq_3_3_all,
    `PrescribedLp.eq_3_3_interval,
    `PrescribedLp.initialInterval_all,
    `PrescribedLp.highParameters_open,
    `PrescribedLp.highParameters_closed,
    `PrescribedLp.Spherical.HighSolves.implicit,
    `PrescribedLp.Spherical.linearized_equivalence,
    `PrescribedLp.Auxiliary.unique,
    `PrescribedLp.Spherical.ClassOn.bound,
    `PrescribedLp.Spherical.initial_index,
    `PrescribedLp.Spherical.admissible_index,
    `PrescribedLp.Spherical.admissible_fredholm,
    `PrescribedLp.Spherical.HighSolves.invertible,
    `PrescribedLp.eq_3_3_select,
    `PrescribedLp.Spherical.compact_auxiliary]),
  (`PrescribedLp.theorem_3_3_uniform, [
    `PrescribedLp.theorem_3_3,
    `PrescribedLp.Uniform.Family.regular,
    `PrescribedLp.Uniform.Family.bounds,
    `PrescribedLp.auxiliary_holder_bound]),
  (`PrescribedLp.auxiliary_no_data_independent_bound, [
    `PrescribedLp.auxiliary_constant]),
  (`PrescribedLp.parameters_open, [
    `PrescribedLp.Spherical.Solves.implicit]),
  (`PrescribedLp.parameters_closed, [
    `PrescribedLp.auxiliary_selection,
    `PrescribedLp.EK.holder_auxiliary,
    `PrescribedLp.annulus_selection]),
  (`PrescribedLp.Spherical.Solves.implicit, [
    `PrescribedLp.Spherical.Elliptic.invertible,
    `PrescribedLp.Spherical.Admissible.elliptic,
    `PrescribedLp.Spherical.Admissible.linearize]),
  (`PrescribedLp.Spherical.Elliptic.invertible, [
    `PrescribedLp.Spherical.Elliptic.invertible_of,
    `PrescribedLp.Spherical.shifted_surjective,
    `PrescribedLp.Spherical.Elliptic.compact_bound]),
  (`PrescribedLp.EK.holder_prescribed, [
    `PrescribedLp.EK.hessian_holder,
    `TauCeti.PDE.Prescribed.exists_evansKrylov_interior_holder]),
  (`PrescribedLp.EK.holder_auxiliary, [
    `PrescribedLp.EK.hessian_holder,
    `TauCeti.PDE.Prescribed.exists_evansKrylov_interior_holder]),
  (`PrescribedLp.Spherical.Problem.degree_four, [
    `PrescribedLp.Spherical.Problem.conjugate_degree,
    `PrescribedLp.Spherical.Problem.initial_unique,
    `PrescribedLp.Spherical.Problem.bound,
    `PrescribedLp.Spherical.Problem.phi_compact,
    `PrescribedLp.Spherical.Problem.phi_continuous,
    `PrescribedLp.Spherical.compact_embed4,
    `PrescribedLp.index_from_local,
    `PrescribedLp.index_on_path]),
  (`PrescribedLp.Spherical.Problem.conjugate_degree, [
    `PrescribedLp.Spherical.Problem.tilde_expanding,
    `PrescribedLp.Spherical.Problem.tilde_eq_3_4,
    `PrescribedLp.Spherical.Problem.tilde_at_one,
    `PrescribedLp.Spherical.exp4_deriv,
    `PrescribedLp.Spherical.log4_deriv,
    `PrescribedLp.local_degrees,
    `PrescribedLp.ExpandingLine.linear_index]),
  (`PrescribedLp.Spherical.Problem.tilde_linearization, [
    `PrescribedLp.Spherical.Problem.graph4_deriv,
    `PrescribedLp.Spherical.Admissible.linearize]),
  (`PrescribedLp.Spherical.Problem.tilde_eq_3_4, [
    `PrescribedLp.Spherical.Problem.graph4_deriv,
    `PrescribedLp.Spherical.unit_derivative,
    `PrescribedLp.Spherical.trace_laplace,
    `PrescribedLp.Spherical.speedWeight_one]),
  (`PrescribedLp.Spherical.Problem.tilde_spectrum, [
    `PrescribedLp.Spherical.Problem.tilde_expanding,
    `PrescribedLp.sphere_affine_eigen_constant,
    `PrescribedLp.ExpandingLine.nondegenerate,
    `PrescribedLp.ExpandingLine.multiplicity_one,
    `PrescribedLp.ExpandingLine.sub_bijective]),
  (`PrescribedLp.Spherical.Problem.lift_continuous, [
    `PrescribedLp.Spherical.Problem.joint_four,
    `PrescribedLp.Spherical.Problem.joint_sections,
    `PrescribedLp.Spherical.Problem.joint_hess]),
  (`PrescribedLp.Spherical.norm_comparison, [
    `PrescribedLp.Spherical.jet_norm_of_sphereBound,
    `PrescribedLp.Spherical.read4_bound]),
  (`PrescribedLp.Spherical.restrict4_bijective, [
    `PrescribedLp.Spherical.four_of_even,
    `PrescribedLp.Spherical.realize4_inj]),
  (`PrescribedLp.lemma_2_1, [
    `PrescribedLp.ChouWang.lemma_2_1,
    `PrescribedLp.largestRadius_max]),
  (`PrescribedLp.Isotropic.minkowski_integral, [
    `PrescribedLp.Isotropic.minkowski_divergence,
    `PrescribedLp.Isotropic.integral_tr,
    `PrescribedLp.Isotropic.lift_divergence]),
  (`PrescribedLp.Spherical.Problem.bound, [
    `PrescribedLp.Spherical.fixed_fifth,
    `PrescribedLp.theorem_2_5_radial,
    `PrescribedLp.fixed_point_uniform,
    `PrescribedLp.Spherical.norm_comparison]),
  (`PrescribedLp.Spherical.Problem.phi_compact, [
    `PrescribedLp.Spherical.compact_of_fifth,
    `PrescribedLp.Spherical.compact_fields,
    `PrescribedLp.Spherical.Problem.phi_fifth,
    `PrescribedLp.Spherical.auxiliary_fifth,
    `PrescribedLp.theorem_3_3,
    `PrescribedLp.auxiliary_holder_bound]),
  (`PrescribedLp.theorem_3_3_counterexample, [
    `PrescribedLp.auxiliary_no_data_independent_bound,
    `PrescribedLp.Auxiliary.unique]),
  (`PrescribedLp.Spherical.linearized_invertible, [
    `PrescribedLp.Spherical.Solves.linearized_solution,
    `PrescribedLp.Spherical.Solves.linearized_unique,
    `PrescribedLp.Spherical.higher_schauder,
    `PrescribedLp.Spherical.response_move,
    `PrescribedLp.Spherical.Solves.response_eq,
    `PrescribedLp.Spherical.Solves.implicit]),
  (`PrescribedLp.Spherical.linearized_3_3, [
    `PrescribedLp.theorem_3_3,
    `PrescribedLp.Spherical.linearized_3_3_at,
    `PrescribedLp.Spherical.HolderModel.ofOrder,
    `PrescribedLp.Spherical.linearized_initial,
    `PrescribedLp.Spherical.speedWeight_one,
    `PrescribedLp.Spherical.trace_laplace,
    `PrescribedLp.Spherical.linearized_equivalence,
    `PrescribedLp.Spherical.linearized_invertible,
    `PrescribedLp.Spherical.graph_equivalence,
    `PrescribedLp.Spherical.Admissible.maps_higher,
    `PrescribedLp.Spherical.operator_path,
    `PrescribedLp.Spherical.path_index,
    `PrescribedLp.Spherical.HighSolves.invertible]),
  (`PrescribedLp.Regularization.trace, [
    `PrescribedLp.Regularization.frames,
    `PrescribedLp.Trace.auxiliary_total,
    `PrescribedLp.Trace.hess_bound_total,
    `PrescribedLp.Trace.component_bound,
    `PrescribedLp.frame_limit,
    `PrescribedLp.MovingJet.sum_arc,
    `PrescribedLp.MovingJet.rhs,
    `PrescribedLp.Prescribed.trace_pos]),
  (`PrescribedLp.Prescribed.regularization, [
    `PrescribedLp.Auxiliary.regularization,
    `PrescribedLp.AuxiliarySequence.converges,
    `PrescribedLp.smooth_auxiliary_family,
    `PrescribedLp.annulus_selection_uniform,
    `PrescribedLp.auxiliary_limit,
    `PrescribedLp.Auxiliary.unique,
    `PrescribedLp.fixed_regularity]),
  (`PrescribedLp.Spherical.Problem.initial_on_frontier, [
    `PrescribedLp.Spherical.Problem.phi_zero,
    `PrescribedLp.Spherical.fifthBall_interior,
    `PrescribedLp.Spherical.infinite_dimension,
    `PrescribedLp.Spherical.compact_of_fifth]),
  (`PrescribedLp.Spherical.fifthBall_not_open, [
    `PrescribedLp.Spherical.fifthBall_interior,
    `PrescribedLp.Spherical.zero_mem_fifthBall]),
  (`PrescribedLp.highParameters_open, [
    `PrescribedLp.Spherical.high_path_local,
    `PrescribedLp.Spherical.HighSolves.implicit,
    `PrescribedLp.Spherical.higher_residual,
    `PrescribedLp.Spherical.HighSolves.invertible,
    `PrescribedLp.Spherical.ResidualAt.partial,
    `PrescribedLp.Spherical.Varies.restrict,
    `PrescribedLp.Spherical.Varies.after,
    `PrescribedLp.Spherical.Admissible.negative_partial,
    `PrescribedLp.Spherical.linearized_equivalence,
    `PrescribedLp.Spherical.linearized_invertible,
    `PrescribedLp.Spherical.HolderModel.decompose]),
  (`PrescribedLp.highParameters_closed, [
    `PrescribedLp.eq_3_3_select,
    `PrescribedLp.eq_3_3_uniform,
    `PrescribedLp.Spherical.compact_auxiliary,
    `PrescribedLp.Uniform.Family.regular,
    `PrescribedLp.Spherical.HolderModel.compact_into,
    `PrescribedLp.Spherical.HolderModel.jet_limit,
    `PrescribedLp.auxiliary_limit,
    `PrescribedLp.auxiliary_selection,
    `PrescribedLp.EK.holder_auxiliary]),
  (`PrescribedLp.christoffel_minkowski_estimate, [
    `PrescribedLp.remark_2_4,
    `PrescribedLp.ChristoffelMinkowski.to_speed_equation,
    `PrescribedLp.SymmetricMean.concave,
    `PrescribedLp.SymmetricMean.ratio_add,
    `PrescribedLp.SymmetricMean.average]),
  (`PrescribedLp.Spherical.HighSolves.invertible, [
    `PrescribedLp.Spherical.Linearizes.injective,
    `PrescribedLp.Spherical.Elliptic.injective,
    `PrescribedLp.Spherical.admissible_fredholm,
    `PrescribedLp.Spherical.Linearizes.fredholm,
    `PrescribedLp.Spherical.compact_zeroth,
    `PrescribedLp.Spherical.initial_index,
    `PrescribedLp.Spherical.linearized_initial,
    `PrescribedLp.Spherical.admissible_index,
    `PrescribedLp.Spherical.operator_on_path,
    `PrescribedLp.Spherical.path_index]),
  (`PrescribedLp.eq_2_2, [
    `PrescribedLp.Prescribed.max_bound,
    `PrescribedLp.Prescribed.min_bound]),
  (`PrescribedLp.eq_2_3, [
    `PrescribedLp.Gradient.critical_direction,
    `PrescribedLp.Gradient.critical_eigenvector,
    `PrescribedLp.Gradient.radiiForm_eq]),
  (`PrescribedLp.Spherical.Problem.tilde_resolvent, [
    `PrescribedLp.Spherical.Problem.tilde_eq_3_4,
    `PrescribedLp.Spherical.shifted_unique,
    `PrescribedLp.sphere_affine_eigen_constant]),
  (`PrescribedLp.theorem_1_1_boundary, [
    `PrescribedLp.theorem_1_1,
    `PrescribedLp.Gradient.principal_curvatures,
    `PrescribedLp.Gradient.GeometricSolution.normal,
    `PrescribedLp.Gradient.GeometricSolution.boundary]),
  (`PrescribedLp.eq_3_3_interval, [
    `PrescribedLp.initialInterval_all,
    `PrescribedLp.highParameters_open,
    `PrescribedLp.highParameters_closed,
    `PrescribedLp.Spherical.HighSolves.implicit,
    `PrescribedLp.Spherical.admissible_index,
    `PrescribedLp.Uniform.Family.regular,
    `PrescribedLp.Spherical.HolderModel.select]),
  (`PrescribedLp.eq_3_3_select, [
    `PrescribedLp.eq_3_3_data,
    `PrescribedLp.Spherical.compact_auxiliary,
    `PrescribedLp.Uniform.auxiliary_family,
    `PrescribedLp.Uniform.Family.hessian,
    `PrescribedLp.Spherical.HolderModel.select,
    `PrescribedLp.Spherical.HolderModel.components,
    `PrescribedLp.Spherical.HolderModel.compact_into,
    `PrescribedLp.Spherical.HolderModel.jet_limit,
    `PrescribedLp.auxiliary_limit,
    `PrescribedLp.JetLimit.shifted_radii]),
  (`PrescribedLp.guan_guan, [
    `PrescribedLp.guan_prescribed,
    `PrescribedLp.guan_support,
    `PrescribedLp.fixed_regularity_lipschitz,
    `PrescribedLp.regularity_step,
    `PrescribedLp.Gradient.principal_curvatures,
    `PrescribedLp.Prescribed.to_hypersurface,
    `PrescribedLp.Guan.branch,
    `PrescribedLp.Guan.restrict_degree,
    `PrescribedLp.Spherical.Problem.degree_four,
    `PrescribedLp.guan_estimate,
    `PrescribedLp.guan_approx,
    `PrescribedLp.auxiliary_selection,
    `PrescribedLp.Guan.datum_tendsto]),
  (`PrescribedLp.guan_estimate, [
    `PrescribedLp.guan_auxiliary_bounds,
    `PrescribedLp.Auxiliary.trace_at_one,
    `PrescribedLp.Trace.speed_laplace,
    `PrescribedLp.Auxiliary.radii_at_one,
    `PrescribedLp.radii_lower,
    `PrescribedLp.support_between_radii,
    `PrescribedLp.Auxiliary.first_from_trace,
    `PrescribedLp.Uniform.radial_bound]),
  (`PrescribedLp.guan_approx, [
    `PrescribedLp.guan_raw,
    `PrescribedLp.Approximation.mollify_derivative_bound,
    `PrescribedLp.Approximation.mollify_difference,
    `PrescribedLp.Uniform.normalized_jet_bound,
    `PrescribedLp.Uniform.bound_of_jet]),
  (`PrescribedLp.eq_3_2_iff_prescribed, [
    `PrescribedLp.eq_3_2_iff,
    `PrescribedLp.prescribed_iff_auxiliary,
    `PrescribedLp.speed_eq_quotient,
    `PrescribedLp.curvature_quotient,
    `PrescribedLp.fixed_iff,
    `PrescribedLp.rootDatum,
    `PrescribedLp.normalizedElem]),
  (`PrescribedLp.theorem_3_3_sphere, [
    `PrescribedLp.theorem_3_3,
    `PrescribedLp.eq_3_2_iff,
    `PrescribedLp.speed_eq_quotient,
    `PrescribedLp.eq_3_3_interval,
    `PrescribedLp.Auxiliary.unique]),
  (`PrescribedLp.theorem_3_3_sphere_uniform, [
    `PrescribedLp.theorem_3_3_uniform,
    `PrescribedLp.eq_3_2_iff,
    `PrescribedLp.Uniform.Family.bounds,
    `PrescribedLp.auxiliary_holder_bound])]

run_cmd do
  let env ← getEnv
  for (n, expected) in proofPaths do
    let some ci := env.find? n | throwError "Missing result {n}"
    unless ci.isTheorem do throwError "{n} is not a theorem"
    let path := dependencies env n
    if n == `PrescribedLp.theorem_1_1 then
      for d in [`PrescribedLp.guan_guan, `PrescribedLp.guan_support,
          `PrescribedLp.theorem_3_3_counterexample] do
        if path.contains d then logError m!"Proof of {n} uses {d}"
    if n == `PrescribedLp.remark_2_4 then
      for d in [`PrescribedLp.speed, `PrescribedLp.speed_pow_dim_le_det,
          `PrescribedLp.Prescribed.radii_lower_bound] do
        if path.contains d then logError m!"Proof of {n} uses {d}"
    if n == `PrescribedLp.eq_3_3_interval then
      for d in [`PrescribedLp.auxiliary_exists, `PrescribedLp.parameters_closed,
          `PrescribedLp.theorem_3_3, `PrescribedLp.auxiliary_limit_C2] do
        if path.contains d then logError m!"Proof of {n} uses {d}"
    for d in expected do
      if (env.find? d).isNone then
        logError m!"Unknown declaration {d}"
      else unless path.contains d do
        logError m!"Proof of {n} does not use {d}"
  logInfo m!"Traced {proofPaths.length} proofs."

open PrescribedLp

/- Check the geometric conclusion of Theorem 1.1 without the project's
predicates for support functions, curvature or boundary regularity. -/
section Journal
open Metric Filter Topology Set TauCeti
open scoped RealInnerProductSpace ContDiff Manifold
variable {n k ℓ : ℕ} {p : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin (n+1))

set_option maxHeartbeats 850000 in
example (hk₀ : 1 ≤ k) (hk : k < n) (hp : 1 < p) (hpk : p < k + 1)
    (hℓ : 2 ≤ ℓ) (f : RoundSphere n → ℝ)
    (hf : ∀ x, 0 < f x) (he : ∀ x, f (-x) = f x) (hd : ContMDiff (𝓡 n) 𝓘(ℝ) ℓ f) :
    ∃ K : Set V, IsCompact K ∧ (0 : V) ∈ interior K ∧ (∀ z ∈ K, -z ∈ K) ∧ StrictConvex ℝ K ∧
      (∀ α : ℝ, 0 < α → α < 1 → ∀ z ∈ frontier K,
        ∃ d : V → ℝ, ContDiffAt ℝ (ℓ+1) d z ∧ fderiv ℝ d z ≠ 0 ∧
          (∀ᶠ y in 𝓝 z, y ∈ frontier K ↔ d y = 0) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U,
            dist (iteratedFDeriv ℝ (ℓ+1) d x) (iteratedFDeriv ℝ (ℓ+1) d y) ≤ C * dist x y ^ α) ∧
      ∀ z ∈ frontier K, ∃ (x : RoundSphere n) (N : V → V)
        (e : OrthonormalBasis (Fin n) ℝ (ℝ ∙ (x : V))ᗮ) (κ : Fin n → ℝ),
        (∀ y : V, (‖y‖ = 1 ∧ ∀ u ∈ K, ⟪u,y⟫ ≤ ⟪z,y⟫) ↔ y = (x : V)) ∧
        N z = (x : V) ∧ ContDiffAt ℝ ℓ N z ∧
        (∀ᶠ w in 𝓝[frontier K] z, ‖N w‖ = 1 ∧ ∀ u ∈ K, ⟪u,N w⟫ ≤ ⟪w,N w⟫) ∧
        (∀ i, 0 < κ i) ∧ (∀ i, fderiv ℝ N z (e i) = κ i • (e i : V)) ∧
        f x * ⟪z,(x : V)⟫ ^ (p-1) *
          (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ I, κ i) = 1 := by
  obtain ⟨K,hc,h₀,heven,hstrict,hr,hb⟩ :=
    PrescribedLp.theorem_1_1_boundary hk₀ hk hp hpk hℓ f hf he hd
  refine ⟨K,hc,h₀,heven,hstrict,?_,?_⟩
  · intro α hα hα' z hz
    obtain ⟨d,hreg,hder,hzero⟩ := hr α hα hα' z hz
    exact ⟨d,hreg.cont,hder,hzero,hreg.holder⟩
  · intro z hz
    obtain ⟨x,e,κ,hx,⟨N,hN⟩,hκ,heig,heq⟩ := hb z hz
    have hdiff : DifferentiableAt ℝ N z :=
      hN.2.1.differentiableAt (by exact_mod_cast (show ℓ ≠ 0 by omega))
    exact ⟨x,N,e,κ,hx,hN.1,hN.2.1,hN.2.2.1,hκ,heig N hdiff hN.2.2.1,heq⟩

end Journal

-- Halving the horizontal semiaxis multiplies the constant on p. 4 by four.
example (n : ℕ) : ChouWang.constant n = 4 * (32 * (n + 1 : ℝ) / Real.sqrt 27) := by
  unfold ChouWang.constant
  ring

#print axioms theorem_1_1
#print axioms theorem_1_1_boundary
#print axioms guan_guan
#print axioms theorem_1_1_smooth
#print axioms lemma_2_1
#print axioms eq_2_2
#print axioms eq_2_3
#print axioms lemma_2_2
#print axioms proposition_2_3
#print axioms remark_2_4
#print axioms christoffel_minkowski_estimate
#print axioms theorem_2_5
#print axioms eq_3_1_constant
#print axioms proposition_3_1_corollary_3_2
#print axioms eq_3_2_iff_prescribed
#print axioms theorem_3_3_sphere
#print axioms theorem_3_3_sphere_uniform
#print axioms theorem_3_3_uniform
#print axioms theorem_3_3_counterexample
#print axioms Spherical.HighSolves.invertible
#print axioms Spherical.HighSolves.implicit
#print axioms eq_3_3_select
#print axioms eq_3_3_interval
#print axioms Spherical.linearized_3_3
#print axioms Spherical.Problem.tilde_eq_3_4
#print axioms Spherical.Problem.tilde_resolvent
#print axioms Spherical.Problem.tilde_spectrum
#print axioms Spherical.Problem.initial_on_frontier
#print axioms Spherical.Problem.degree_four
