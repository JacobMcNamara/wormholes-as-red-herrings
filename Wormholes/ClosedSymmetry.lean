module

public import Wormholes.SymmetryCompactness

/-!
# Closed systems of unitary symmetries

Paired pointwise coordinates record each operator and its inverse. Linearity,
norm preservation, and the identity `dist (U x) y = dist x (U⁻¹ y)` are closed
conditions on those coordinates. The last identity recovers both inverse laws
without requiring continuity of evaluation at a varying argument.

Consequently, a maximal family specified by closed compatibility conditions
has closed image in paired coordinates. Combining this with compact commuting
cylinder approximations gives a compact image. The completeness (maximality)
and compatibility hypotheses are explicit; no QFT reconstruction is assumed to
have been established by these lemmas.
-/

@[expose] public section

open Set

namespace Wormholes

variable {SymmetryIndex B : Type*} {E : B → Type*}
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℂ (E b)]

/-- The space of paired pointwise operator/inverse coordinates on all slices. -/
abbrev SymmetryCoordinates (E : B → Type*) :=
  ∀ a : Bool × (Σ b, E b), E a.2.1

/-- Closed algebraic and metric relations characterizing families of complex
linear isometry equivalences, with their inverse maps recorded separately. -/
def IsUnitaryCoordinateFamily (f : SymmetryCoordinates E) : Prop :=
  (∀ b (x y : E b), f (false, ⟨b, x + y⟩) = f (false, ⟨b, x⟩) + f (false, ⟨b, y⟩)) ∧
  (∀ b (c : ℂ) (x : E b), f (false, ⟨b, c • x⟩) = c • f (false, ⟨b, x⟩)) ∧
  (∀ b (x : E b), ‖f (false, ⟨b, x⟩)‖ = ‖x‖) ∧
  (∀ b (x y : E b), dist (f (false, ⟨b, x⟩)) y = dist x (f (true, ⟨b, y⟩)))

/-- All the coordinate conditions are closed in the product topology. -/
theorem isClosed_isUnitaryCoordinateFamily :
    IsClosed {f : SymmetryCoordinates E | IsUnitaryCoordinateFamily f} := by
  simp only [IsUnitaryCoordinateFamily, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun b => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun b => isClosed_iInter fun c => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply _) ((continuous_apply _).const_smul c)
  · exact isClosed_iInter fun b => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply _).norm continuous_const
  · exact isClosed_iInter fun b => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq ((continuous_apply _).dist continuous_const)
        (continuous_const.dist (continuous_apply _))

/-- Actual unitary families satisfy the paired coordinate conditions. -/
theorem isUnitaryCoordinateFamily_unitaryAndInverseValues
    (U : SymmetryIndex → ∀ b, E b ≃ₗᵢ[ℂ] E b) (g : SymmetryIndex) :
    IsUnitaryCoordinateFamily (unitaryAndInverseValues U g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b x y
    exact (U g b).map_add x y
  · intro b c x
    exact (U g b).map_smul c x
  · intro b x
    exact (U g b).norm_map x
  · intro b x y
    simpa only [unitaryAndInverseValues, Bool.false_eq_true, ite_false, ite_true,
      LinearIsometryEquiv.apply_symm_apply] using
      (U g b).dist_map x ((U g b).symm y)

/-- The metric coordinate relation implies the forward inverse law. -/
theorem coordinateFamily_apply_inverse
    {f : SymmetryCoordinates E} (hf : IsUnitaryCoordinateFamily f)
    (b : B) (y : E b) :
    f (false, ⟨b, f (true, ⟨b, y⟩)⟩) = y := by
  apply dist_eq_zero.mp
  rw [hf.2.2.2 b, dist_self]

/-- The metric coordinate relation also implies the reverse inverse law. -/
theorem coordinateFamily_inverse_apply
    {f : SymmetryCoordinates E} (hf : IsUnitaryCoordinateFamily f)
    (b : B) (x : E b) :
    f (true, ⟨b, f (false, ⟨b, x⟩)⟩) = x := by
  apply (dist_eq_zero.mp ?_).symm
  rw [← hf.2.2.2 b, dist_self]

/-- Every family satisfying the closed coordinate relations is represented by
actual unitary operators, with the prescribed inverse coordinates. -/
theorem exists_unitaryFamily_of_coordinates
    {f : SymmetryCoordinates E} (hf : IsUnitaryCoordinateFamily f) :
    ∃ V : ∀ b, E b ≃ₗᵢ[ℂ] E b,
      unitaryAndInverseValues (fun _ : Unit => V) () = f := by
  let L (b : B) : E b →ₗᵢ[ℂ] E b :=
    { toFun := fun x => f (false, ⟨b, x⟩)
      map_add' := hf.1 b
      map_smul' := hf.2.1 b
      norm_map' := hf.2.2.1 b }
  have hsurj (b : B) : Function.Surjective (L b) := by
    intro y
    exact ⟨f (true, ⟨b, y⟩), coordinateFamily_apply_inverse hf b y⟩
  let V (b : B) := LinearIsometryEquiv.ofSurjective (L b) (hsurj b)
  refine ⟨V, ?_⟩
  funext a
  rcases a with ⟨tag, b, x⟩
  cases tag with
  | false => rfl
  | true =>
    change (V b).symm x = f (true, ⟨b, x⟩)
    apply (V b).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (coordinateFamily_apply_inverse hf b x).symm

/-- A family containing exactly all unitary coordinate families satisfying a
closed compatibility predicate has closed image. The `hfull` hypothesis is the
explicit maximality requirement; it is not inferred from a chosen subgroup. -/
theorem isClosed_unitaryFamily_range
    (U : SymmetryIndex → ∀ b, E b ≃ₗᵢ[ℂ] E b) (P : SymmetryCoordinates E → Prop)
    (hP : IsClosed {f | P f})
    (hsound : ∀ g, P (unitaryAndInverseValues U g))
    (hfull : ∀ f, IsUnitaryCoordinateFamily f → P f →
      ∃ g, unitaryAndInverseValues U g = f) :
    IsClosed (Set.range (unitaryAndInverseValues U)) := by
  have heq : Set.range (unitaryAndInverseValues U) =
      {f | IsUnitaryCoordinateFamily f} ∩ {f | P f} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨isUnitaryCoordinateFamily_unitaryAndInverseValues U g, hsound g⟩
    · rintro ⟨hunitary, hp⟩
      exact hfull f hunitary hp
  rw [heq]
  exact isClosed_isUnitaryCoordinateFamily.inter hP

/-- A maximal family satisfying closed compatibility conditions has compact
paired-coordinate image when commuting compact operators approximate every
vector on every slice. -/
theorem isCompact_closedSymmetry_range
    {J : B → Type*} [∀ b, CompleteSpace (E b)]
    (U : SymmetryIndex → ∀ b, E b ≃ₗᵢ[ℂ] E b)
    (K : ∀ b, J b → E b →L[ℂ] E b)
    (hcompact : ∀ b j, IsCompactOperator (K b j))
    (hcommute : ∀ b j g x, U g b (K b j x) = K b j (U g b x))
    (happrox : ∀ b (x : E b), ∀ ε > 0, ∃ j y, dist (K b j y) x < ε)
    (P : SymmetryCoordinates E → Prop) (hP : IsClosed {f | P f})
    (hsound : ∀ g, P (unitaryAndInverseValues U g))
    (hfull : ∀ f, IsUnitaryCoordinateFamily f → P f →
      ∃ g, unitaryAndInverseValues U g = f) :
    IsCompact (Set.range (unitaryAndInverseValues U)) := by
  have hc := isCompact_unitaryAndInverse_pointwiseClosure U K hcompact hcommute happrox
  rwa [(isClosed_unitaryFamily_range U P hP hsound hfull).closure_eq] at hc

/-- Compactness transfers from the paired-coordinate image to a faithfully
represented symmetry space carrying the induced pointwise topology. -/
theorem compactSpace_of_isEmbedding_symmetryCoordinates [TopologicalSpace SymmetryIndex]
    (U : SymmetryIndex → ∀ b, E b ≃ₗᵢ[ℂ] E b)
    (hembed : Topology.IsEmbedding (unitaryAndInverseValues U))
    (hcompact : IsCompact (Set.range (unitaryAndInverseValues U))) : CompactSpace SymmetryIndex := by
  apply isCompact_univ_iff.mp
  apply hembed.isCompact_iff.mpr
  simpa only [Set.image_univ] using hcompact

omit [∀ b, NormedSpace ℂ (E b)] in
/-- Fixing the tensor-unit state is a closed coordinate condition. -/
theorem isClosed_symmetry_unit_constraint (b : B) (v : E b) :
    IsClosed {f : SymmetryCoordinates E | f (false, ⟨b, v⟩) = v} :=
  isClosed_eq (continuous_apply _) continuous_const

/-- Naturality with respect to a specified bounded linear evolution operator
is a closed condition on the forward pointwise coordinates. -/
theorem isClosed_symmetry_naturality_constraint
    (b c : B) (T : E b →L[ℂ] E c) :
    IsClosed {f : SymmetryCoordinates E |
      ∀ x, f (false, ⟨c, T x⟩) = T (f (false, ⟨b, x⟩))} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_apply _) (T.continuous.comp (continuous_apply _))

omit [∀ b, NormedSpace ℂ (E b)] in
/-- Compatibility with a continuous tensor-preparation map is closed. The map
can in particular be a continuous bilinear tensorator evaluated on pure tensors. -/
theorem isClosed_symmetry_tensor_constraint
    (a b c : B) (τ : E a × E b → E c) (hτ : Continuous τ) :
    IsClosed {f : SymmetryCoordinates E |
      ∀ x y, f (false, ⟨c, τ (x, y)⟩) =
        τ (f (false, ⟨a, x⟩), f (false, ⟨b, y⟩))} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (continuous_apply _) (hτ.comp ((continuous_apply _).prodMk (continuous_apply _)))

end Wormholes
