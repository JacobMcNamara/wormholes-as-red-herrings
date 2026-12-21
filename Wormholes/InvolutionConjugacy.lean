module

public import Wormholes.Grading
public import SuperHilbert.InvolutionConjugacy

/-! Compatibility names for unitary conjugacy of finite-dimensional involutions. -/

public section

namespace Wormholes

export SuperHilbert (unitary_involution_conjugacy)

namespace Grading

export SuperHilbert.Grading (component_isProj component_parity exists_unitary_intertwiner)

end Grading

end Wormholes
