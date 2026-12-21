module

public import Wormholes.SpatialForgetArrowOfTime
public import Wormholes.SpatialBoundaryPointwise

/-!
# Incoming restrictions on a disjoint union

Transport along the sum comparison keeps every individual piece
identification. The incoming chart on a family therefore acts on both
sets of restrictions independently, including the empty family.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.ForgetArrowOfTime

open CategoryTheory ComponentMaps

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}
  {A B : Boundary.{w} Component} {T : E} (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor)

theorem incoming_join (x : ComponentMaps componentFunctor A T) (y : ComponentMaps componentFunctor B T) :
    pull componentFunctor (eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A B).symm)
      (forgetArrow.incoming (join componentFunctor x y)) =
      join componentFunctor (forgetArrow.incoming x) (forgetArrow.incoming y) := by
  let U := (hermitianData.dual A).sum (hermitianData.dual B)
  let V := hermitianData.dual (A.sum B)
  have hi : ∀ i : U.Index, U.piece i = V.piece i := by
    rintro (i | i) <;> rfl
  have he : (show U ⟶ V from Boundary.pointwise U.piece V.piece (fun i => eqToHom (hi i))) =
      eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A B).symm :=
    Boundary.pointwise_eqToHom U.piece V.piece hi
  erw [← he]
  funext i
  rcases i with i | i
  · change componentFunctor.map (𝟙 (hermitianData.reverseArrowOfTime.obj (A.piece i))) ≫
      forgetArrow.incoming x i = forgetArrow.incoming x i
    erw [componentFunctor.map_id, Category.id_comp]
  · change componentFunctor.map (𝟙 (hermitianData.reverseArrowOfTime.obj (B.piece i))) ≫
      forgetArrow.incoming y i = forgetArrow.incoming y i
    erw [componentFunctor.map_id, Category.id_comp]

theorem incoming_empty (T : E) :
    pull componentFunctor (eqToHom (Boundary.map_empty.{w} hermitianData.reverseArrowOfTime).symm)
      (forgetArrow.incoming (nil componentFunctor T)) = nil componentFunctor T := by
  funext i
  exact PEmpty.elim i

end Wormholes.Spatial.Germ.Outward.ForgetArrowOfTime
