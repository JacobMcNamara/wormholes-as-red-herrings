module

public import Wormholes.BUBordismDaggerFunctor

/-!
# Non-degeneracy in the σ-strong topology (C.2)

Write T(β) = 𝒵(C_A(β)). For β > 0, self-adjointness and the
semigroup law give
(T(β) − 1)†(T(β) − 1) = T(2β) − 2T(β) + 1.
The right side tends σ-weakly to zero if T(β) tends σ-weakly to
the identity. This is the required σ-strong limit.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Filter
open scoped Topology

namespace Wormholes.TracePairingData.BordismDaggerFunctor

variable {Closed Obj : Type*} [Star Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [∀ X Y : C, Norm (X ⟶ Y)]
  {𝒵 : BordismDaggerFunctor bordisms C} {targetStructure : WStar.Presentation C}

theorem Nondegenerate.strong (n : 𝒵.Nondegenerate targetStructure cylinders) (A : Obj) :
    Tendsto (fun t => targetStructure.weak ((𝒵.map (cylinders.cyl A t) - 𝟙 (𝒵.obj A)) ≫
      TauCeti.dagger (𝒵.map (cylinders.cyl A t) - 𝟙 (𝒵.obj A)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t => t + t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hs : Tendsto (fun t : ℝ => t + t) (𝓝[>] 0) (𝓝 (0 + 0)) :=
        (continuousAt_id.add continuousAt_id).continuousWithinAt
      simpa only [zero_add] using hs
    · filter_upwards [self_mem_nhdsWithin] with t ht using add_pos ht ht
  have he := (((n A).comp ht).sub (n A)).sub ((n A).sub
    (tendsto_const_nhds (x := targetStructure.weak (𝟙 (𝒵.obj A)))))
  simp only [sub_self] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, TauCeti.dagger_sub, ← 𝒵.adjoint, cylinders.self A t ht, TauCeti.dagger_id,
    Preadditive.comp_sub, Preadditive.sub_comp, Category.id_comp, Category.comp_id,
    cylinders.add A t t ht ht, 𝒵.comp, map_sub]

end Wormholes.TracePairingData.BordismDaggerFunctor
