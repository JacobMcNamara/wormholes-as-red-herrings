module

public import Mathlib
public import SuperHilbert.Grading

/-! Compatibility names for the analytic grading of a complex inner product space. -/

public section

namespace Wormholes

export SuperHilbert (Grading)

namespace Grading

export SuperHilbert.Grading (mk rec recOn casesOn ctorIdx noConfusion noConfusionType
  parity involutive Homogeneous
  homogeneous_false homogeneous_true homogeneous_zero component component_false_apply
  component_true_apply homogeneous_component components_sum component_of_homogeneous
  component_component eq_zero_of_even_and_odd inner_eq_zero_of_ne components_orthogonal
  norm_sq_components subspace mem_subspace isClosed_subspace parity_symm parity_adjoint
  linearMap_ext_of_homogeneous bilinearMap_ext_of_homogeneous
  continuousBilinearMap_ext_of_homogeneous)

namespace mk

export SuperHilbert.Grading.mk (inj injEq noConfusion sizeOf_spec)

end mk

namespace Homogeneous

export SuperHilbert.Grading.Homogeneous (add smul eq_1)

end Homogeneous

end Grading

end Wormholes
