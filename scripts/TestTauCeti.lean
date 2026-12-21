module

import Lean
import TauCeti.Analysis.CStarAlgebra.Category.Functor
import TauCeti.Analysis.CStarAlgebra.Compression
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.InnerProductSpace.Category
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky
import TauCeti.CategoryTheory.Monoidal.Linear
import TauCeti.RepresentationTheory.Compact.Invariants
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# Selected upstream interfaces

Run separately from the application build. See `docs/TauCeti.md` for the
distinctions between these hypotheses and the ones used in reconstruction.
-/

open CategoryTheory TauCeti

universe u

#synth DaggerCategory (HilbertCat.{0,u} ℂ)
#synth DaggerPreadditive (HilbertCat.{0,u} ℂ)
#synth DaggerLinear ℂ (HilbertCat.{0,u} ℂ)
#synth CStarCategory (HilbertCat.{0,u} ℂ)

noncomputable example (X : HilbertCat.{0,u} ℂ) : CStarAlgebra (End X) := inferInstance

example {X Y : HilbertCat.{0,u} ℂ} (f : X ⟶ Y) :
    ‖f ≫ TauCeti.dagger f‖ = ‖f‖ ^ 2 := CStarCategory.norm_self_comp_dagger f

#check @ContRepresentation.isProj_haarAverageMap
#check @ContRepresentation.schur_orthogonality_self

open Lean in
run_cmd do
  let selected := #[
    ``TauCeti.dagger_inv, ``TauCeti.IsUnitary.toIso, ``CategoryTheory.NatTrans.unitaryIso,
    ``TauCeti.CStarCategory.norm_self_comp_dagger, ``CategoryTheory.End.instCStarAlgebra,
    ``CategoryTheory.End.nonneg_iff, ``CategoryTheory.Functor.norm_map,
    ``TauCeti.HilbertCat.instCStarCategoryComplex,
    ``CategoryTheory.smul_tensorHom, ``CategoryTheory.tensorHom_smul,
    ``lp.mapCLM, ``lp.mapCLM_single, ``lp.mapCLM_comp, ``lp.norm_mapCLM,
    ``lp.adjoint_mapCLM, ``lp.isSelfAdjoint_mapCLM_iff,
    ``ContinuousLinearMap.tendsto_apply_of_dense,
    ``IsSelfAdjoint.nonneg_of_star_mul_mul_eq_neg_imp_eq_zero,
    ``TauCeti.ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le,
    ``StarSubalgebra.closure_image_toPointwiseConvergenceCLM,
    ``StarSubalgebra.closure_image_ofCLM,
    ``StarSubalgebra.closure_unitBall_eq_unitBall_double_centralizer,
    ``VonNeumannAlgebra.image_ofCLM_adjoin_eq_closure,
    ``PositiveLinearMap.gnsVector, ``PositiveLinearMap.denseRange_toGNS,
    ``TauCeti.isProbabilityMeasure_haarProb, ``ContRepresentation.isUnitary_iff_norm_map,
    ``ContRepresentation.isProj_haarAverageMap, ``ContRepresentation.range_haarAverageMap,
    ``ContRepresentation.integral_character_eq_finrank_invariants,
    ``ContRepresentation.schur_orthogonality_self, ``ContRepresentation.schur_orthogonality_basis,
    ``ContRepresentation.schur_orthogonality]
  for n in selected do
    for ax in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
  logInfo m!"Checked {selected.size} upstream declarations for nonstandard axioms."
