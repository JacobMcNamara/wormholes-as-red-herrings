module

public import Wormholes.AntiunitaryAtEmpty
public import Wormholes.QFTPrecomposition
public import Wormholes.KetBordismDisjointUnion
public import Wormholes.SpatialKetDisjointUnion

/-!
# The antiunitary 𝒯̂ on a disjoint union

Compare the tensor product of the two cylinder states with the
state for the disjoint union. In the order Ā ⊔ B̄, exchanging
the two middle factors contributes the Koszul sign. In the
order B̄ ⊔ Ā there is no further sign. The limit of the matrix
coefficients determines 𝒯̂_{A ⊔ B} on pure tensors.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward Filter
open scoped Topology
universe y w u v i j

namespace TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders₁ :
    bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders₁} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}
  (𝒵₂ : QFTWithBilinearTensorMap boundaryOps partitionFunction) {A B X Y : Obj}

/-- Only the two middle vectors need to be homogeneous. -/
theorem QFTWithBilinearTensorMap.map_ketPermutation (p q : Bool)
    (x : 𝒵₂.evolution.stateSpace A) (u : 𝒵₂.evolution.stateSpace B) (v : 𝒵₂.evolution.stateSpace X)
      (y : 𝒵₂.evolution.stateSpace Y)
    (hu : (𝒵₂.gradedTensor.grade B).Homogeneous p u) (hv : (𝒵₂.gradedTensor.grade X).Homogeneous q v) :
    𝒵₂.map (boundaryOps.ketPermutation A B X Y)
      (𝒵₂.gradedTensor.pure _ _ (𝒵₂.gradedTensor.pure A B x u) (𝒵₂.gradedTensor.pure X Y v y)) =
      (if p && q then (-1 : ℂ) else 1) •
        𝒵₂.gradedTensor.pure _ _ (𝒵₂.gradedTensor.pure A X x v) (𝒵₂.gradedTensor.pure B Y u y) := by
  simp only [BoundaryOps.ketPermutation, 𝒵₂.comp, 𝒵₂.assoc, 𝒵₂.reassoc, 𝒵₂.pair, 𝒵₂.ident,
    𝒵₂.swap B X p q u v hu hv, map_smul, smul_apply]

end TracePairingData

namespace UnitaryBordism.Cylinders

open TracePairingData

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component} {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData}
    {cylinders₂ : unitaryBordisms.Cylinders}
  [TopologicalSpace unitaryBordisms.Closed] {ht : cylinders₂.Thermal}
  {partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection}
    (𝒵₁ : cylinders₂.Theory.{y} ht partitionFunction)

local notation "emptyBoundary" => Boundary.empty Component
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

/-- Tensoring the kets and relabeling gives the ket of the tensor. -/
theorem op_ketBordism_pair (f : BordismIsoClass boundaryFunctor hermitianData A B)
    (g : BordismIsoClass boundaryFunctor hermitianData X Y) :
    𝒵₁.evolution.op (ketBordism hermitianData (A.sum X) (B.sum Y) (unitaryBordisms.union.tensor hermitianData
      f g)) 𝒵₁.evolution.one =
      𝒵₁.map (ketTensorMap hermitianData A B X Y)
        (𝒵₁.pure _ _ (𝒵₁.evolution.op (ketBordism hermitianData A B f) 𝒵₁.evolution.one)
          (𝒵₁.evolution.op (ketBordism hermitianData X Y g) 𝒵₁.evolution.one)) := by
  have h := 𝒵₁.pre_apply (Boundary.unitL (emptyBoundary))
    (ketBordism hermitianData (A.sum X) (B.sum Y) (unitaryBordisms.union.tensor hermitianData f g))
      𝒵₁.evolution.one
  erw [unitaryBordisms.bordismGluing.pre_eq cylinders₂.toCylinders ht cylinders₂.stable, ketBordism_pair,
    𝒵₁.post, 𝒵₁.unitL, 𝒵₁.tensor_naturality] at h
  exact h.symm

/-- The boundary identification in the formula for |N ⊔ M⟩_Bord
exchanges the two middle factors with the Koszul sign. -/
theorem map_ketBordismPair (p q : Bool)
    (x : 𝒵₁.evolution.stateSpace B) (u : 𝒵₁.evolution.stateSpace (conjugateBoundary A))
      (v : 𝒵₁.evolution.stateSpace Y) (y : 𝒵₁.evolution.stateSpace (conjugateBoundary X))
    (hu : (𝒵₁.grade (conjugateBoundary A)).Homogeneous p u) (hv : (𝒵₁.grade Y).Homogeneous q v) :
    𝒵₁.map (ketTensorMap hermitianData A B X Y)
      (𝒵₁.pure _ _ (𝒵₁.pure B (conjugateBoundary A) x u) (𝒵₁.pure Y (conjugateBoundary X) v y)) =
      (if p && q then (-1 : ℂ) else 1) •
        𝒵₁.pure _ _ (𝒵₁.pure B Y x v) (𝒵₁.map (eqToHom (Boundary.map_sum hermitianData.bar A X).symm)
          (𝒵₁.pure (conjugateBoundary A) (conjugateBoundary X) u y)) := by
  let N := 𝒵₁.toQFTWithBilinearTensorMap
  change N.map ((cylinders₂.ops ht).comp ((cylinders₂.ops ht).pair ((cylinders₂.ops ht).ident (B.sum Y))
      (eqToHom (Boundary.map_sum hermitianData.bar A X).symm))
    ((cylinders₂.ops ht).ketPermutation B (conjugateBoundary A) Y (conjugateBoundary X)))
    (N.gradedTensor.pure _ _ (N.gradedTensor.pure B (conjugateBoundary A) x u) (N.gradedTensor.pure Y
      (conjugateBoundary X) v y)) = _
  erw [N.comp, N.map_ketPermutation (B := conjugateBoundary A) (Y := conjugateBoundary X) p q x u v y hu hv,
    map_smul, N.pair, N.ident]
  rfl

private theorem inner_norm_ext {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v w : E} (hn : ‖w‖ = ‖v‖) (h : inner ℂ v w = inner ℂ v v) : v = w := by
  have e : ‖v - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), h, inner_self_eq_norm_sq, hn]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e))

/-- Among vectors z of norm ‖x‖, the identities
⟨x ⊗ z | C_A(t)⟩ = ⟨x | Ĉ_A(t) x⟩ for every t > 0 determine z = 𝒯̂_A x. -/
theorem 𝒯_eq_of_coeff (x : 𝒵₁.evolution.stateSpace A) (z : 𝒵₁.evolution.stateSpace (conjugateBoundary A))
    (hn : ‖z‖ = ‖x‖)
    (h : ∀ t : ℝ, 0 < t →
      inner ℂ (𝒵₁.pure A (conjugateBoundary A) x z) (𝒵₁.evolution.op (ketBordism hermitianData A A
        (cylinders₂.cyl A t)) 𝒵₁.evolution.one) =
        inner ℂ x (𝒵₁.evolution.op (cylinders₂.cyl A t) x)) :
    𝒯 𝒵₁ A x = z := by
  obtain ⟨w,rfl⟩ := (𝒯 𝒵₁ A).surjective z
  rw [LinearIsometryEquiv.norm_map] at hn
  apply congrArg (𝒯 𝒵₁ A)
  apply inner_norm_ext hn
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (𝒵₁.evolution.nondegenerate A w))
  apply ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (𝒵₁.evolution.nondegenerate A x)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact (h t ht').symm.trans (𝒯_matrix_coeff 𝒵₁ (cylinders₂.cyl A t) w x).symm

private theorem pure_inner (x x' : 𝒵₁.evolution.stateSpace A) (y y' : 𝒵₁.evolution.stateSpace B) :
    inner ℂ (𝒵₁.pure A B x y) (𝒵₁.pure A B x' y') = inner ℂ x x' * inner ℂ y y' :=
  𝒵₁.gradedFactorization.pure_inner A B x x' y y'

theorem 𝒯_homogeneous {p : Bool} {x : 𝒵₁.evolution.stateSpace A} (hx : (𝒵₁.grade A).Homogeneous p x) :
    (𝒵₁.grade (conjugateBoundary A)).Homogeneous p (𝒯 𝒵₁ A x) := by
  unfold Grading.Homogeneous at hx ⊢
  rw [← 𝒯_even, hx]
  split <;> simp

/-- With Ā and B̄ in that order, 𝒯̂_{A ⊔ B}(x ⊗ y) is
(−1)^{pq} 𝒯̂_A x ⊗ 𝒯̂_B y for homogeneous x,y of parities p,q,
under the identification of the conjugate disjoint union. -/
theorem 𝒯_tensor (p q : Bool) (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace B)
    (hx : (𝒵₁.grade A).Homogeneous p x) (hy : (𝒵₁.grade B).Homogeneous q y) :
    𝒯 𝒵₁ (A.sum B) (𝒵₁.pure A B x y) =
      (if p && q then (-1 : ℂ) else 1) •
        𝒵₁.map (eqToHom (Boundary.map_sum hermitianData.bar A B).symm)
          (𝒵₁.pure (conjugateBoundary A) (conjugateBoundary B) (𝒯 𝒵₁ A x) (𝒯 𝒵₁ B y)) := by
  apply 𝒯_eq_of_coeff
  · have e (X Y : Boundary.{w} Component) (v : 𝒵₁.evolution.stateSpace X) (w : 𝒵₁.evolution.stateSpace Y) :
        ‖𝒵₁.pure X Y v w‖ = ‖v‖ * ‖w‖ := 𝒵₁.gradedFactorization.pure_norm X Y v w
    erw [norm_smul, LinearIsometryEquiv.norm_map, e, e,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    split <;> simp
  intro t ht'
  have m := map_ketBordismPair 𝒵₁ (A := A) (X := B) p q x (𝒯 𝒵₁ A x) y (𝒯 𝒵₁ B y)
    (𝒯_homogeneous 𝒵₁ hx) hy
  have e : cylinders₂.cyl (A.sum B) t = unitaryBordisms.union.tensor hermitianData (cylinders₂.cyl A t)
    (cylinders₂.cyl B t) := by
    rw [cylinders₂.cyl_pos _ _ ht', cylinders₂.cyl_pos _ _ ht', cylinders₂.cyl_pos _ _ ht']
    exact cylinders₂.union A B t ht'
  erw [e, op_ketBordism_pair 𝒵₁ (cylinders₂.cyl A t) (cylinders₂.cyl B t), map_smul, ← m,
    (𝒵₁.map (ketTensorMap hermitianData A A B B)).inner_map_map, pure_inner 𝒵₁,
    ← 𝒯_matrix_coeff 𝒵₁ (cylinders₂.cyl A t), ← 𝒯_matrix_coeff 𝒵₁ (cylinders₂.cyl B t)]
  have en : 𝒵₁.evolution.op (unitaryBordisms.union.tensor hermitianData (cylinders₂.cyl A t)
    (cylinders₂.cyl B t)) (𝒵₁.pure A B x y) =
      𝒵₁.pure A B (𝒵₁.evolution.op (cylinders₂.cyl A t) x) (𝒵₁.evolution.op (cylinders₂.cyl B t) y) :=
    𝒵₁.tensor_naturality _ _ x y
  erw [en, pure_inner 𝒵₁]

private theorem on_parts {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [AddCommGroup W] (grading : Grading V) (f g : V → W)
    (hf : ∀ a d, f (a + d) = f a + f d) (hg : ∀ a d, g (a + d) = g a + g d)
    (h : ∀ p u, grading.Homogeneous p u → f u = g u) (v : V) : f v = g v := by
  rw [← grading.components_sum v, hf, hg, h false _ (grading.homogeneous_component _ _),
    h true _ (grading.homogeneous_component _ _)]

/-- Reverse the two conjugate outputs and the tensor formula requires
no degree choices. The swap is the symmetry of the boundary category. -/
theorem 𝒯_tensor_reverse (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace B) :
    𝒯 𝒵₁ (A.sum B) (𝒵₁.pure A B x y) =
      𝒵₁.map (Boundary.swap (conjugateBoundary B) (conjugateBoundary A) ≫
        eqToHom (Boundary.map_sum hermitianData.bar A B).symm)
        (𝒵₁.pure (conjugateBoundary B) (conjugateBoundary A) (𝒯 𝒵₁ B y) (𝒯 𝒵₁ A x)) := by
  let v := 𝒵₁.map (Boundary.swap (conjugateBoundary B) (conjugateBoundary A) ≫
    eqToHom (Boundary.map_sum hermitianData.bar A B).symm)
  have aux (p q : Bool) (u : 𝒵₁.evolution.stateSpace A) (w : 𝒵₁.evolution.stateSpace B)
      (hu : (𝒵₁.grade A).Homogeneous p u) (hw : (𝒵₁.grade B).Homogeneous q w) :
      𝒯 𝒵₁ (A.sum B) (𝒵₁.pure A B u w) =
        v (𝒵₁.pure (conjugateBoundary B) (conjugateBoundary A) (𝒯 𝒵₁ B w) (𝒯 𝒵₁ A u)) := by
    unfold v
    erw [𝒯_tensor 𝒵₁ p q u w hu hw, 𝒵₁.comp, 𝒵₁.swap (conjugateBoundary B) (conjugateBoundary A) q p _ _
      (𝒯_homogeneous 𝒵₁ hw) (𝒯_homogeneous 𝒵₁ hu), map_smul, Bool.and_comm q p]
    rfl
  refine on_parts (𝒵₁.grade A) (fun u => 𝒯 𝒵₁ (A.sum B) (𝒵₁.pure A B u y))
    (fun u => v (𝒵₁.pure _ _ (𝒯 𝒵₁ B y) (𝒯 𝒵₁ A u))) ?_ ?_ ?_ x
  · intro u w
    erw [map_add, add_apply, map_add]
  · intro u w
    erw [map_add, map_add, map_add]
  intro p u hu
  refine on_parts (𝒵₁.grade B) (fun w => 𝒯 𝒵₁ (A.sum B) (𝒵₁.pure A B u w))
    (fun w => v (𝒵₁.pure _ _ (𝒯 𝒵₁ B w) (𝒯 𝒵₁ A u))) ?_ ?_
    (fun q w hw => aux p q u w hu hw) y
  · intro a d
    erw [map_add, map_add]
  · intro a d
    erw [map_add, map_add, add_apply, map_add]

end UnitaryBordism.Cylinders
end Wormholes
