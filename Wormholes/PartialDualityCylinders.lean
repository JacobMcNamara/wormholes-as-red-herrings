module

public import Wormholes.HeadHexagon
public import Wormholes.RealizesPost

/-!
# From partial duality of cylinders to duality in 𝒞_BU^fd

To prove compatibility with disjoint union on endomorphisms,
it suffices to check C_A(t) and C_{B ⊔ C}(t) at a common t > 0.
Cut cylinders from the bordisms and use naturality for the pieces
that remain. Extend the identity to 𝒞_BU^HS by continuity and
then restrict to the images of Hilbert–Schmidt projectors.
-/

@[expose] public noncomputable section
open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets}

namespace KetBoundaryIsos

/-- Partial duality in C commutes with disjoint union of an endomorphism of A and one of B ⊔ C. -/
def DualityOnEndomorphismPairs (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (A B C : Obj) : Prop :=
  ∀ (f : bordisms.Hom A A) (g : bordisms.Hom (disjointUnion.obj B C) (disjointUnion.obj B C)),
    ketBoundaryIsos.dualizeRightOutput (disjointUnion.obj A (disjointUnion.obj B C)) (disjointUnion.obj A B) C
        (boundaryOps.post (boundaryOps.reassoc A B C) (disjointUnion.pair f g)) =
      boundaryOps.pre (boundaryOps.reassoc A (disjointUnion.obj B C) (kets.bar C))
        (disjointUnion.pair f (ketBoundaryIsos.dualizeRightOutput (disjointUnion.obj B C) B C g))

/-- The case A = B follows from compatibility with the symmetry on A ⊔ A and disjoint union. -/
theorem DualityAndSymmetry.dualityOnEndomorphismPairs {ketBoundaryIsos : boundaryOps.KetBoundaryIsos}
    (h : ketBoundaryIsos.DualityAndSymmetry) (A C : Obj) :
    ketBoundaryIsos.DualityOnEndomorphismPairs A A C := fun f g => h.pair f g

/-- The disjoint union identity restricted to C_A(t) and C_{B ⊔ C}(t) for the same t > 0. -/
def DualityOnCylinderPairs (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (A B C : Obj) : Prop :=
  ∀ r, 0 < r →
    ketBoundaryIsos.dualizeRightOutput (disjointUnion.obj A (disjointUnion.obj B C)) (disjointUnion.obj A B) C
        (boundaryOps.post (boundaryOps.reassoc A B C) (disjointUnion.pair (cylinders.cyl A r)
          (cylinders.cyl (disjointUnion.obj B C) r))) =
      boundaryOps.pre (boundaryOps.reassoc A (disjointUnion.obj B C) (kets.bar C))
        (disjointUnion.pair (cylinders.cyl A r) (ketBoundaryIsos.dualizeRightOutput (disjointUnion.obj B C) B C
          (cylinders.cyl (disjointUnion.obj B C) r)))

theorem DualityOnEndomorphismPairs.cylinder {ketBoundaryIsos : boundaryOps.KetBoundaryIsos} {A B C : Obj}
    (h : ketBoundaryIsos.DualityOnEndomorphismPairs A B C) :
    ketBoundaryIsos.DualityOnCylinderPairs A B C := fun _ _ => h _ _

end KetBoundaryIsos

namespace SymmetricLaws

variable (symmetricLaws : boundaryOps.SymmetricLaws)
  {V W Y : ProjectorImage bordisms partitionFunction traceFolds} (v : V.HSProjector) (w : W.HSProjector)
    (y : Y.HSProjector)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

include symmetricLaws in
private theorem pre_reassoc_comp {A B C D' : Obj} (f : bordisms.Hom A A) (g : bordisms.Hom B B)
    (h : bordisms.Hom C C) (x : bordisms.Hom (disjointUnion.obj A (disjointUnion.obj B C)) D') :
    bordisms.comp (boundaryOps.pre (boundaryOps.reassoc A B C) x) (disjointUnion.pair (disjointUnion.pair f
      g) h) =
      boundaryOps.pre (boundaryOps.reassoc A B C) (bordisms.comp x (disjointUnion.pair f (disjointUnion.pair
        g h))) := by
  unfold pre
  rw [bordisms.reverse, disjointUnion.dagger, disjointUnion.dagger, symmetricLaws.posts.reassoc_natural
    symmetricLaws.coherent,
    bordisms.reverse, disjointUnion.dagger, disjointUnion.dagger, bordisms.invol, bordisms.invol, bordisms.invol]

/-- Cut each endomorphism twice so the two middle cylinders have the same parameter. Use naturality on the remaining pieces. -/
theorem dualityOnEndomorphismPairs_of_cylinder {A B C : Obj}
    (hc : symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C) :
    symmetricLaws.ketBoundaryIsos.DualityOnEndomorphismPairs A B C := by
  intro f g
  obtain ⟨s, hs, f', hf⟩ := cylinders.cut f
  obtain ⟨t, ht, g', hg⟩ := cylinders.cut g
  let r := min s t / 2
  have hr : 0 < r := half_pos (lt_min hs ht)
  have hsr : 0 < s - r :=
    sub_pos.mpr ((half_lt_self (lt_min hs ht)).trans_le (min_le_left _ _))
  have htr : 0 < t - r :=
    sub_pos.mpr ((half_lt_self (lt_min hs ht)).trans_le (min_le_right _ _))
  have ha : cylinders.cyl A s = bordisms.comp (cylinders.cyl A (s-r)) (cylinders.cyl A r) := by
    rw [← cylinders.add _ _ _ hsr hr, sub_add_cancel]
  have hb : cylinders.cyl (disjointUnion.obj B C) t =
      bordisms.comp (disjointUnion.pair (cylinders.cyl B (t-r)) (cylinders.cyl C (t-r)))
        (cylinders.cyl (disjointUnion.obj B C) r) := by
    rw [← symmetricLaws.coherent.cylinder _ _ _ htr, ← cylinders.add _ _ _ htr hr, sub_add_cancel]
  rw [← hf, ← hg, ha, hb, disjointUnion.interchange, disjointUnion.interchange, ← symmetricLaws.glue.post_comp,
    symmetricLaws.posts.reassoc_natural symmetricLaws.coherent, symmetricLaws.coherent.dualizeRightOutput_comp,
      hc r hr, symmetricLaws.glue.comp_pre,
    symmetricLaws.pre_reassoc_comp, ← disjointUnion.interchange, ← disjointUnion.interchange,
      symmetricLaws.coherent.dualizeRightOutput_comp]

/-- Up to associators, the counit at W ⊔ Y is 1_W tensored with the counit at Y. -/
def CounitTensorIdentity : Prop :=
  ∀ {Y : ProjectorImage bordisms partitionFunction traceFolds} (y : Y.HSProjector),
    symmetricLaws.tensorMap (symmetricLaws.assocIso w y v).inv (𝟙 (symmetricLaws.dualObj v)) ≫
      symmetricLaws.rightDualityCounit (symmetricLaws.prodHSProjector w y) v =
      (symmetricLaws.assocIso w (symmetricLaws.prodHSProjector y v) (symmetricLaws.dualHSProjector v)).hom ≫
        symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.rightDualityCounit y v)

include hi hh in
/-- A head swap followed by the block swap only moves the other two factors. -/
theorem headSwap_swap :
    (symmetricLaws.headSwap w v y).hom ≫ (symmetricLaws.swapIso v (symmetricLaws.prodHSProjector w y)).hom =
      symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.swapIso v y).hom ≫ (symmetricLaws.assocIso w y v).inv := by
  have he : symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.swapIso v y).hom ≫ symmetricLaws.tensorMap (𝟙 W)
    (symmetricLaws.swapIso y v).hom =
      𝟙 (symmetricLaws.prod W (symmetricLaws.prod V Y)) := by
    simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp,
      symmetricLaws.swapIso_comp hi, TensorData.PartialComposition.tensorHom_id]
  apply (cancel_mono (symmetricLaws.swapIso (symmetricLaws.prodHSProjector w y) v).hom).mp
  rw [Category.assoc, symmetricLaws.swapIso_comp hi, Category.comp_id, hh w y v, Category.assoc,
    Iso.inv_hom_id_assoc, ← Category.assoc, he, Category.id_comp]
  exact symmetricLaws.headSwap_hom w v y

include hi hh in
theorem dualizeFirstOutput_headSwap_of_counit
    (hc : symmetricLaws.tensorMap (symmetricLaws.assocIso w y v).inv (𝟙 (symmetricLaws.dualObj v)) ≫
        symmetricLaws.rightDualityCounit (symmetricLaws.prodHSProjector w y) v =
      (symmetricLaws.assocIso w (symmetricLaws.prodHSProjector y v) (symmetricLaws.dualHSProjector v)).hom ≫
        symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.rightDualityCounit y v)) :
    symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector w y) v (symmetricLaws.prodHSProjector w
      (symmetricLaws.prodHSProjector v y))
      (symmetricLaws.headSwap w v y).hom =
    (symmetricLaws.assocIso w (symmetricLaws.prodHSProjector v y) (symmetricLaws.dualHSProjector v)).hom ≫
      symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.dualizeFirstOutput y v (symmetricLaws.prodHSProjector v y)
        (𝟙 _)) := by
  have ht : symmetricLaws.tensorMap (symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.swapIso v y).hom ≫
    (symmetricLaws.assocIso w y v).inv)
        (𝟙 (symmetricLaws.dualObj v)) =
      symmetricLaws.tensorMap (symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.swapIso v y).hom)
        (𝟙 (symmetricLaws.dualObj v)) ≫
        symmetricLaws.tensorMap (symmetricLaws.assocIso w y v).inv (𝟙 (symmetricLaws.dualObj v)) := by
    simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]
  have hn := symmetricLaws.assocIso_natural w (symmetricLaws.prodHSProjector v y)
    (symmetricLaws.dualHSProjector v)
    w (symmetricLaws.prodHSProjector y v) (symmetricLaws.dualHSProjector v) (𝟙 W)
      (symmetricLaws.swapIso v y).hom (𝟙 _)
  rw [symmetricLaws.dualizeFirstOutput_counit, symmetricLaws.dualizeFirstOutput_counit,
    symmetricLaws.headSwap_swap v w y hi hh, Category.id_comp,
    ht, Category.assoc, hc, ← Category.assoc, hn]
  simp only [Category.assoc, tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]

include hi hh in
theorem dualityTensorIdentity_of_evaluation (hc : symmetricLaws.CounitTensorIdentity v w) :
    symmetricLaws.DualityTensorIdentity v w :=
  fun y => symmetricLaws.dualizeFirstOutput_headSwap_of_counit v w y hi hh (hc y)

/-- Extend the disjoint union identity to Hilbert–Schmidt endomorphisms of A and of B ⊔ C. -/
theorem dualizeRightOutputUnitary_dualityOnEndomorphismPairs {A B C : Obj}
    (hc : symmetricLaws.ketBoundaryIsos.DualityOnEndomorphismPairs A B C)
    (a : bordisms.HSHom partitionFunction A A) (b : bordisms.HSHom partitionFunction (disjointUnion.obj B C)
      (disjointUnion.obj B C)) :
    symmetricLaws.dualizeRightOutputUnitary partitionFunction (disjointUnion.obj A (disjointUnion.obj B C))
      (disjointUnion.obj A B) C
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction _ (boundaryOps.reassoc A B C)
          (disjointUnion.tensor partitionFunction _ _ _ _ a b)) =
      bordisms.dagger partitionFunction (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction _
        (boundaryOps.reassoc A (disjointUnion.obj B C) (kets.bar C))
        (bordisms.dagger partitionFunction (disjointUnion.tensor partitionFunction _ _ _ _ a
          (symmetricLaws.dualizeRightOutputUnitary partitionFunction (disjointUnion.obj B C) B C b)))) := by
  induction a using (bordisms.homKernel partitionFunction A A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd p q hp hq => simp only [map_add, add_apply, hp, hq]
  | hsmul r p hp =>
    simp only [map_smul, smul_apply, map_smulₛₗ, starRingEnd_apply,
      star_star, hp]
  | hket f =>
    induction b using (bordisms.homKernel partitionFunction (disjointUnion.obj B C)
      (disjointUnion.obj B C)).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd p q hp hq => simp only [map_add, hp, hq]
    | hsmul r p hp =>
      simp only [map_smul, map_smulₛₗ, starRingEnd_apply, star_star, hp]
    | hket g =>
      rw [disjointUnion.tensor_ket, symmetricLaws.ketBoundaryIsos.postUnitary_ket,
        symmetricLaws.dualizeRightOutputUnitary_ket,
        symmetricLaws.dualizeRightOutputUnitary_ket, disjointUnion.tensor_ket, bordisms.dagger_ket,
          symmetricLaws.ketBoundaryIsos.postUnitary_ket, bordisms.dagger_ket]
      exact congrArg (bordisms.ket partitionFunction) (hc f g)

/-- Precomposing by the associator acts by the adjoint of the geometric reassociation. -/
theorem outKet_assoc_comp {A B C D' : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector) (b : B.HSProjector) (c : C.HSProjector) (d : D'.HSProjector)
    (f : symmetricLaws.prod A (symmetricLaws.prod B C) ⟶ D') :
    (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector a b) c).outKet ((symmetricLaws.assocIso a
      b c).hom ≫ f) =
      bordisms.dagger partitionFunction (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction _
        (boundaryOps.reassoc A.obj B.obj C.obj)
        (bordisms.dagger partitionFunction ((symmetricLaws.prodHSProjector a (symmetricLaws.prodHSProjector
          b c)).outKet f))) := by
  apply (bordisms.dagger partitionFunction).injective
  erw [bordisms.dagger_invol, ← (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector a b)
    c).outKet_dagger cylinders d,
    ← (symmetricLaws.prodHSProjector a (symmetricLaws.prodHSProjector b c)).outKet_dagger cylinders d,
      imageDagger_comp,
    ← symmetricLaws.assocIso_unitary]
  exact symmetricLaws.outKet_comp_post d _ _ _ (symmetricLaws.realizesPost_reassoc a b c)

/-- Apply Frobenius reciprocity by composing with the counit on the last two factors. -/
theorem dualizeRightOutput_pre_counit {X : ProjectorImage bordisms partitionFunction traceFolds}
    (x : X.HSProjector) (g : X ⟶ symmetricLaws.prod Y V) :
    symmetricLaws.dualizeRightOutputEquiv x y v g = symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj v)) ≫
      symmetricLaws.rightDualityCounit y v := by
  have he := symmetricLaws.dualizeRightOutputEquiv_natural (symmetricLaws.prodHSProjector y v) y v x y g (𝟙 _)
    (𝟙 _) (𝟙 V)
  simpa only [rightDualityCounit, symmetricLaws.dualEndHom_id, tensorMap,
    TensorData.PartialComposition.tensorHom_id,
    Category.comp_id, Category.id_comp] using he

set_option maxHeartbeats 600000 in
/-- Deduce the formula for the counit at a tensor product from the disjoint union identity for bordisms. -/
theorem rightDualityCounit_tensor (hc : symmetricLaws.ketBoundaryIsos.DualityOnEndomorphismPairs W.obj Y.obj
    V.obj) :
    symmetricLaws.tensorMap (symmetricLaws.assocIso w y v).inv (𝟙 (symmetricLaws.dualObj v)) ≫
      symmetricLaws.rightDualityCounit (symmetricLaws.prodHSProjector w y) v =
      (symmetricLaws.assocIso w (symmetricLaws.prodHSProjector y v) (symmetricLaws.dualHSProjector v)).hom ≫
        symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.rightDualityCounit y v) := by
  rw [← symmetricLaws.dualizeRightOutput_pre_counit v (symmetricLaws.prodHSProjector w y)
    (symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector y v))]
  apply (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector w (symmetricLaws.prodHSProjector y v))
    (symmetricLaws.dualHSProjector v)).outKet_injective
  rw [symmetricLaws.dualizeRightOutputEquiv_ket, symmetricLaws.outKet_post _ _ _
    (symmetricLaws.realizesPost_reassoc w y v),
    symmetricLaws.outKet_assoc_comp w (symmetricLaws.prodHSProjector y v) (symmetricLaws.dualHSProjector v)
      (symmetricLaws.prodHSProjector w y)]
  unfold tensorMap
  rw [symmetricLaws.outKet_tensor, w.outKet_id cylinders, rightDualityCounit,
    symmetricLaws.dualizeRightOutputEquiv_ket,
    (symmetricLaws.prodHSProjector y v).outKet_id cylinders]
  exact symmetricLaws.dualizeRightOutputUnitary_dualityOnEndomorphismPairs hc w.ket
    (symmetricLaws.prodHSProjector y v).ket

include hi hh in
theorem dualityTensorIdentity_of_pair (hc : ∀ B, symmetricLaws.ketBoundaryIsos.DualityOnEndomorphismPairs
    W.obj B V.obj) :
    symmetricLaws.DualityTensorIdentity v w :=
  symmetricLaws.dualityTensorIdentity_of_evaluation v w hi hh (fun y => symmetricLaws.rightDualityCounit_tensor
    v w y (hc _))

include hi hh in
theorem dualityTensorIdentity_of_cylinder (hc : ∀ B, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs
    W.obj B V.obj) :
    symmetricLaws.DualityTensorIdentity v w :=
  symmetricLaws.dualityTensorIdentity_of_pair v w hi hh (fun B =>
    symmetricLaws.dualityOnEndomorphismPairs_of_cylinder (hc B))

include hi hh in
/-- With W and Y on the same spatial manifold it suffices to use the case A = B. -/
theorem dualizeFirstOutput_headSwap_same (h : W.obj = Y.obj) :
    symmetricLaws.dualizeFirstOutput (symmetricLaws.prodHSProjector w y) v (symmetricLaws.prodHSProjector w
      (symmetricLaws.prodHSProjector v y))
      (symmetricLaws.headSwap w v y).hom =
    (symmetricLaws.assocIso w (symmetricLaws.prodHSProjector v y) (symmetricLaws.dualHSProjector v)).hom ≫
      symmetricLaws.tensorMap (𝟙 W) (symmetricLaws.dualizeFirstOutput y v (symmetricLaws.prodHSProjector v y)
        (𝟙 _)) := by
  apply symmetricLaws.dualizeFirstOutput_headSwap_of_counit v w y hi hh
  apply symmetricLaws.rightDualityCounit_tensor v w y
  rw [h]
  exact symmetricLaws.dualityAndSymmetry.dualityOnEndomorphismPairs _ _

end SymmetricLaws
end Wormholes.TracePairingData.BoundaryOps
