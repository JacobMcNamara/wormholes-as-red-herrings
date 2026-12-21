module

public import Wormholes.PinPresentation
public import Wormholes.PinTestAntiunitarySquare
public import Wormholes.ConstantCylinderPrescribedSquare

/-!
# A prescribed square on the point in an auxiliary spin bordism system

Given a presentation of all bordisms from ∅ and the data at a point Y
below, test whether a natural family of antiunitaries T can satisfy
T_{Ȳ} T_Y = κ̂ for the specified κ ∶ Y → Ȳ̄.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open TracePairingData PinPoint

universe h v r i
variable {Obj : Type v} {bordisms : Bordisms.{0,v,r} Circles Obj}
  {cylinders : bordisms.Cylinders} {ht : cylinders.Thermal} {J : Bordisms.Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht J)}

open Test

/-- Compatibility with the small interval diagram. The local Euclidean
evolution is constant. The reflection, its conjugate, and the two
possible point automorphisms have the indicated relabeling rules.
The last two fields identify closed components by holonomy. -/
structure PointPatch (boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht J)) where
  point : Obj
  doubleConjugation : boundaryOps.Iso point (bordisms.bar (bordisms.bar point))
  forward : Iso positivePoint (bar positivePoint) → boundaryOps.Iso point (bordisms.bar point)
  backward : Iso (bar positivePoint) positivePoint → boundaryOps.Iso (bordisms.bar point) (bordisms.bar (bordisms.bar point))
  loop : Iso positivePoint positivePoint → boundaryOps.Iso point point
  product : ∀ (g : Iso (bar positivePoint) positivePoint) (f : Iso positivePoint (bar positivePoint)),
    boundaryOps.comp (backward g) (forward f) = boundaryOps.comp doubleConjugation (loop (PinPoint.comp g f))
  deck : loop (twist positivePoint) = boundaryOps.twist point
  cylinder : bordisms.Hom point point
  conjugateCylinder : bordisms.Hom (bordisms.bar point) (bordisms.bar point)
  cyl : ∀ t ht, cylinders.atTime point t ht = cylinder
  cylBar : ∀ t ht, cylinders.atTime (bordisms.bar point) t ht = conjugateCylinder
  conjugate : ∀ e : Iso positivePoint (bar positivePoint),
    J.conj (boundaryOps.post (forward e) cylinder) = boundaryOps.post (backward (barIso e)) conjugateCylinder
  cylinder_ident : boundaryOps.post (loop (ident positivePoint)) cylinder = cylinder
  contraction : bordisms.comp (bordisms.dag (boundaryOps.insertLeft point cylinder cylinder cylinder))
    (boundaryOps.post (boundaryOps.exchangeOuterLeft point (bordisms.bar point))
      (boundaryOps.insertLeft point cylinder cylinder cylinder)) =
      boundaryOps.post (loop path) cylinder
  ket_twist : boundaryOps.post (boundaryOps.pair (boundaryOps.twist point)
    (boundaryOps.ident (bordisms.bar point))) (bordisms.ketBordism point point cylinder) =
    bordisms.ketBordism point point (boundaryOps.post (boundaryOps.twist point) cylinder)
  thermal : bordisms.bordismTrace cylinder = Circles.single (-1)
  periodic : bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist point) cylinder) = Circles.single 1

namespace PointPatch
variable (W : PointPatch boundaryOps) (R : Presentation bordisms)

theorem square :
    boundaryOps.comp (W.backward (barIso (PinPoint.reflection positivePoint))) (W.forward (PinPoint.reflection positivePoint)) =
      boundaryOps.comp W.doubleConjugation (boundaryOps.twist W.point) := by
  erw [W.product (barIso (PinPoint.reflection positivePoint)) (PinPoint.reflection positivePoint), reflection_square, W.deck]

theorem contraction_eq_cylinder : bordisms.comp (bordisms.dag (boundaryOps.insertLeft W.point W.cylinder
    W.cylinder W.cylinder))
    (boundaryOps.post (boundaryOps.exchangeOuterLeft W.point (bordisms.bar W.point))
      (boundaryOps.insertLeft W.point W.cylinder W.cylinder W.cylinder)) = W.cylinder := by
  rw [W.contraction, path_identity, W.cylinder_ident]

/-- The contraction at the point and the two trace values suffice
to rule out T_{Ȳ} T_Y = κ̂ for such a family. -/
theorem no_involution (𝒵 : FunctorialQFT.{h} boundaryOps R.partition)
    (T : ∀ X, 𝒵.evolution.stateSpace X ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (bordisms.bar X))
    (hn : ∀ {X Y} (b : bordisms.Hom X Y) (x : 𝒵.evolution.stateSpace X),
      𝒵.evolution.op (J.conj b) (T X x) = T Y (𝒵.evolution.op b x))
    (hi : ∀ x, T (bordisms.bar W.point) (T W.point x) = 𝒵.map W.doubleConjugation x) : False := by
  refine 𝒵.constantCylinder_no_pair_with_prescribed_square W.point W.cylinder W.conjugateCylinder ?_ ?_
    W.contraction_eq_cylinder W.ket_twist ?_ ?_ W.doubleConjugation (W.forward (PinPoint.reflection positivePoint))
      (W.backward (barIso (PinPoint.reflection positivePoint)))
    W.square (T W.point) (T (bordisms.bar W.point)) ?_ hi
  · intro t ht
    change cylinders.cyl W.point t = W.cylinder
    rw [cylinders.cyl_pos _ _ ht, W.cyl]
  · intro t ht
    change cylinders.cyl (bordisms.bar W.point) t = W.conjugateCylinder
    rw [cylinders.cyl_pos _ _ ht, W.cylBar]
  · change Circles.ζ (bordisms.bordismTrace W.cylinder) = 1
    rw [W.thermal, Circles.antiperiodic]
  · change Circles.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist W.point) W.cylinder)) = -1
    rw [W.periodic, Circles.periodic]
  · intro x
    erw [← W.conjugate, hn]
    rfl

/-- With both the global presentation and the given data at Y,
the partition function on circles admits no QFT with a natural family
of antiunitaries squaring to κ̂ at Y. -/
theorem obstruction (W : PointPatch boundaryOps) (R : Presentation bordisms) :
    ∃ partitionFunction : PartitionFunction bordisms.reflection, partitionFunction.ζ = Circles.ζ ∧
      ¬ ∃ (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) (T : ∀ X, 𝒵.evolution.stateSpace X ≃ₗᵢ⋆[ℂ]
        𝒵.evolution.stateSpace (bordisms.bar X)),
        (∀ {X Y} (b : bordisms.Hom X Y) (x : 𝒵.evolution.stateSpace X),
          𝒵.evolution.op (J.conj b) (T X x) = T Y (𝒵.evolution.op b x)) ∧
          ∀ x, T (bordisms.bar W.point) (T W.point x) = 𝒵.map W.doubleConjugation x := by
  refine ⟨R.partition, rfl, ?_⟩
  rintro ⟨𝒵,T,hn,hi⟩
  exact W.no_involution R 𝒵 T hn hi

end PointPatch

end Wormholes.PinPair
