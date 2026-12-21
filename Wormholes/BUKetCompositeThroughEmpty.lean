module

public import Wormholes.KetNaturality

/-!
# The ket bordism of a composite through ∅

If f ∶ A → ∅ and g ∶ ∅ → B, then |g ∘ f⟩_Bord is the disjoint
union of g and the bordism ∅ → Ā obtained from |f⟩_Bord by the
left unitor. This is an identity of bordisms, before taking states.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {A B C X : Obj}

/-- Apply (3.31) to f ∶ A → ∅ and identify ∅ ⊔ Ā with Ā. -/
def incomingPreparation (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (A : Obj) :
    bordisms.Hom A spatial.empty ≃ bordisms.Hom spatial.empty (kets.bar A) :=
  (kets.ketBordism A spatial.empty).trans (ketBoundaryIsos.postEquiv (boundaryOps.unitL (kets.bar A))).symm

theorem incomingPreparation_post (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)
    (f : bordisms.Hom A spatial.empty) :
    boundaryOps.post (boundaryOps.unitL (kets.bar A)) (incomingPreparation ketBoundaryIsos A f) =
      kets.ketBordism A spatial.empty f :=
  (ketBoundaryIsos.postEquiv (boundaryOps.unitL (kets.bar A))).apply_symm_apply _

theorem tracePairing_incomingPreparation (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)
    (f g : bordisms.Hom A spatial.empty) :
    bordisms.tracePairing (incomingPreparation ketBoundaryIsos A f) (incomingPreparation ketBoundaryIsos A g) =
      bordisms.tracePairing f g := by
  rw [← ketBoundaryIsos.tracePairing_post (boundaryOps.unitL (kets.bar A)), incomingPreparation_post,
    incomingPreparation_post,
    kets.tracePairing_ketBordism]

/-- Join the two empty source components by the canonical unitor. -/
def pairPreparation (boundaryOps : BoundaryOps kets) (g : bordisms.Hom spatial.empty B)
    (z : bordisms.Hom spatial.empty C) :
    bordisms.Hom spatial.empty (disjointUnion.obj B C) :=
  bordisms.comp (disjointUnion.pair g z) (boundaryOps.post (boundaryOps.unitL spatial.empty)
    (spatial.closed.symm 1))

theorem pairPreparation_unitL (unitorLaws : boundaryOps.UnitorLaws) (z : bordisms.Hom spatial.empty C) :
    pairPreparation boundaryOps (spatial.closed.symm 1) z = boundaryOps.post (boundaryOps.unitL C) z := by
  simpa only [pairPreparation, spatial.unit_out] using (unitorLaws.left z (spatial.closed.symm 1)).symm

/-- Slide the cut piece to the second component of the disjoint union. -/
theorem ketBordism_comp_empty_slide (gluing : boundaryOps.Gluing) (ketBoundaryIsos :
    boundaryOps.KetBoundaryIsos) (unitorLaws : boundaryOps.UnitorLaws)
    (g : bordisms.Hom spatial.empty B) (b : bordisms.Hom X spatial.empty) (a : bordisms.Hom A X) :
    kets.ketBordism A B (bordisms.comp g (bordisms.comp b a)) =
      pairPreparation boundaryOps g (bordisms.comp (bordisms.dag (gluing.conj a))
        (incomingPreparation ketBoundaryIsos X b)) := by
  rw [← bordisms.assoc, ← gluing.slide, ← incomingPreparation_post ketBoundaryIsos,
    ← pairPreparation_unitL unitorLaws, pairPreparation,
      pairPreparation, ← bordisms.assoc, ← disjointUnion.interchange,
    spatial.unit_out]

/-- Precomposition by a ∶ A → X becomes postcomposition by (ā)† ∶ X̄ → Ā. -/
theorem incomingPreparation_comp (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)
    (unitorLaws : boundaryOps.UnitorLaws)
    (b : bordisms.Hom X spatial.empty) (a : bordisms.Hom A X) :
    incomingPreparation ketBoundaryIsos A (bordisms.comp b a) =
      bordisms.comp (bordisms.dag (gluing.conj a)) (incomingPreparation ketBoundaryIsos X b) := by
  apply (ketBoundaryIsos.post_equiv (boundaryOps.unitL (kets.bar A))).injective
  have he := ketBordism_comp_empty_slide gluing ketBoundaryIsos unitorLaws (spatial.closed.symm 1) b a
  rw [spatial.unit_in, pairPreparation_unitL unitorLaws] at he
  rw [incomingPreparation_post]
  exact he

/-- Obtain |g ∘ f⟩_Bord from g and the bordism ∅ → Ā
associated to f. The proof cuts off a short incoming cylinder. -/
theorem ketBordism_comp_empty (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)
    (unitorLaws : boundaryOps.UnitorLaws)
    (g : bordisms.Hom spatial.empty B) (f : bordisms.Hom A spatial.empty) :
    kets.ketBordism A B (bordisms.comp g f) = pairPreparation boundaryOps g (incomingPreparation
      ketBoundaryIsos A f) := by
  obtain ⟨t, ht, b, hb⟩ := cylinders.cut (bordisms.dag f)
  have hc := congrArg bordisms.dag hb
  rw [bordisms.reverse, cylinders.self _ _ ht, bordisms.invol] at hc
  rw [← hc, ketBordism_comp_empty_slide gluing ketBoundaryIsos unitorLaws, incomingPreparation_comp gluing
    ketBoundaryIsos unitorLaws]

end Wormholes.TracePairingData.BoundaryOps
