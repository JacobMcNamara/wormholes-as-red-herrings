module

public import Wormholes.BUHSProducts
public import Wormholes.LiftApprox

/-!
# Extending 𝒵 to the von Neumann completion (Lemma C.3)

Let T ∈ 𝒞_BU^vN(A → B). Act with T on |C_A(β)⟩ and apply
the extension of 𝒵 to Hilbert–Schmidt morphisms. For small β > 0
these morphisms in 𝒟 are uniformly bounded. A σ-weak limit point
has the required action on the image of each Hilbert–Schmidt
morphism. Non-degeneracy (C.2) determines it uniquely.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Filter
open scoped Topology WStar.HomNorm

namespace Wormholes.TracePairingData.BordismDaggerFunctor

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {cylinders :
    bordisms.CylinderSemigroup}
  {𝒵 : BordismDaggerFunctor bordisms C} {A B E V : Obj}

variable {targetStructure : WStar.Presentation C} (h : 𝒵.OperatorNormBound partitionFunction traceFolds)
  (n : 𝒵.Nondegenerate targetStructure cylinders)

local notation "hilbertSchmidtMap" => hsMap h.hsNormBound

private theorem collar_bound (cylinders : bordisms.CylinderSemigroup) (A B : Obj) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : vNHom partitionFunction traceFolds A B,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖hilbertSchmidtMap A B (T.val A (bordisms.ket partitionFunction (cylinders.cyl A t)))‖ ≤
        M * ‖T‖ := by
  obtain ⟨N,hN,hn⟩ := left_cylinder_uniform_bound partitionFunction traceFolds cylinders A
  obtain ⟨K,hK,hk⟩ := hsMap_bound h A B
  refine ⟨K * N, mul_nonneg hK (zero_le_one.trans hN), fun T => ?_⟩
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hsmall := (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [hpos, hsmall] with t ht hs
  rw [mul_assoc]
  refine (hk _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [mul_comm N]
  apply vN_norm_le
  intro X
  change ‖compose partitionFunction traceFolds X A B (T.val A (bordisms.ket partitionFunction
    (cylinders.cyl A t)))‖ ≤ _
  rw [multiplier_regularL partitionFunction traceFolds T.property]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (vN_norm_apply_le partitionFunction traceFolds T X) (hn t ht hs.le X)
      (norm_nonneg _) (norm_nonneg _))

theorem lift_exists (targetStructure : WStar.Presentation C) (cylinders : bordisms.CylinderSemigroup)
    (A B : Obj) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : vNHom partitionFunction traceFolds A B,
      ∃ y : 𝒵.obj A ⟶ 𝒵.obj B, ‖y‖ ≤ M * ‖T‖ ∧
        ∀ (V : Obj) (x : bordisms.HSHom partitionFunction V A), hilbertSchmidtMap V A x ≫ y = hilbertSchmidtMap V B (T.val V x) := by
  obtain ⟨M,hM,hm⟩ := collar_bound h cylinders A B
  refine ⟨M,hM,fun T => ?_⟩
  obtain ⟨y,hy,cy⟩ := (targetStructure.hom (𝒵.obj A) (𝒵.obj B)).cluster
    (g := fun t => hilbertSchmidtMap A B (T.val A (bordisms.ket partitionFunction (cylinders.cyl A t)))) (hm T)
  refine ⟨y,hy,fun V x => ?_⟩
  apply targetStructure.weak_injective
  have hc := (targetStructure.precomp (hilbertSchmidtMap V A x)).cluster cy
  have ht := ((targetStructure.hom (𝒵.obj V) (𝒵.obj B)).continuous_weak.comp
    (hilbertSchmidtMap V B).continuous).continuousAt.tendsto.comp
    (regularL_approx partitionFunction traceFolds cylinders (rightLinear_of_inBicommutant partitionFunction
      traceFolds T.property) V x)
  refine eq_of_nhds_neBot (hc.clusterPt.mono (ht.congr' ?_))
  exact Eventually.of_forall fun t => congrArg targetStructure.weak (hsMap_compose traceFolds h.hsNormBound _ x)

/-- The image of T under the extension (C.6).
`lift_action` and `lift_unique` characterize it by composition. -/
def lift (_n : 𝒵.Nondegenerate targetStructure cylinders) (T : vNHom partitionFunction traceFolds A B) :
    𝒵.obj A ⟶ 𝒵.obj B :=
  ((lift_exists h targetStructure cylinders A B).choose_spec.2 T).choose

theorem lift_bound (A B : Obj) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : vNHom partitionFunction traceFolds A B, ‖lift h n T‖ ≤ M * ‖T‖ :=
  ⟨_, (lift_exists h targetStructure cylinders A B).choose_spec.1,
    fun T => ((lift_exists h targetStructure cylinders A B).choose_spec.2 T).choose_spec.1⟩

theorem lift_action (T : vNHom partitionFunction traceFolds A B) (x : bordisms.HSHom partitionFunction V A) :
    hilbertSchmidtMap V A x ≫ lift h n T = hilbertSchmidtMap V B (T.val V x) :=
  ((lift_exists h targetStructure cylinders A B).choose_spec.2 T).choose_spec.2 V x

theorem lift_map (T : vNHom partitionFunction traceFolds A B) (f : bordisms.Hom V A) :
    𝒵.map f ≫ lift h n T = hilbertSchmidtMap V B (T.val V (bordisms.ket partitionFunction f)) := by
  rw [← lift_action, hsMap_ket]

include n in
omit [CommMonoid Closed] [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C] in
theorem ext_on_bordisms {f g : 𝒵.obj A ⟶ 𝒵.obj B}
    (he : ∀ i : bordisms.Hom A A, 𝒵.map i ≫ f = 𝒵.map i ≫ g) : f = g :=
  targetStructure.ext_of_approx (n A) fun t => he (cylinders.cyl A t)

theorem lift_unique (T : vNHom partitionFunction traceFolds A B) (y : 𝒵.obj A ⟶ 𝒵.obj B)
    (hy : ∀ i : bordisms.Hom A A, 𝒵.map i ≫ y = hilbertSchmidtMap A B (T.val A (bordisms.ket partitionFunction i))) :
    y = lift h n T :=
  ext_on_bordisms n fun i => (hy i).trans (lift_map h n T i).symm

end Wormholes.TracePairingData.BordismDaggerFunctor
