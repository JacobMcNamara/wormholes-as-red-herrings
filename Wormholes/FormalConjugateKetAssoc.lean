module

public import Wormholes.FormalConjugateKetAction
public import Wormholes.FormalConjugateKetPermutation

/-! # Associativity of the ket identification on formal conjugates -/

public section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms₁ : TracePairingData reflection}
  {spatial : bordisms₁.SpatialData} {disjointUnion : bordisms₁.TensorData} {cylinders₁ :
    bordisms₁.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders₁} {boundaryOps : BoundaryOps kets} {boundaryGeometry :
    boundaryOps.BoundaryGeometry}
  {conj : ∀ {A B}, bordisms₁.Hom A B → bordisms₁.Hom (kets.bar A) (kets.bar B)}

private theorem ketBordism_assoc_transport (h : boundaryGeometry.ConjugationLaws conj) (b : h.KetLaws)
    {A B C X Y Z : Obj} (f : boundaryOps.Iso X (kets.bar A)) (g : boundaryOps.Iso Y (kets.bar B))
    (k : boundaryOps.Iso Z (kets.bar C)) :
    boundaryOps.comp (b.iso (boundaryOps.reassoc A B C))
      (boundaryOps.comp
        (boundaryOps.comp (h.conjugationTensorator A (disjointUnion.obj B C))
          (boundaryOps.pair f (boundaryOps.ident (kets.bar (disjointUnion.obj B C)))))
        (boundaryOps.pair (boundaryOps.ident X) (boundaryOps.comp (h.conjugationTensorator B C)
          (boundaryOps.pair g k)))) =
    boundaryOps.comp
      (boundaryOps.comp (h.conjugationTensorator (disjointUnion.obj A B) C)
        (boundaryOps.pair (boundaryOps.ident (kets.bar (disjointUnion.obj A B))) k))
      (boundaryOps.comp (boundaryOps.pair (boundaryOps.comp (h.conjugationTensorator A B)
        (boundaryOps.pair f g)) (boundaryOps.ident Z))
        (boundaryOps.reassoc X Y Z)) := by
  apply boundaryGeometry.carrier.ext
  intro z
  obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor X (disjointUnion.obj Y Z)).symm.surjective z
  · have he := congrArg
      (fun t ↦ boundaryGeometry.carrier.map t
        ((boundaryGeometry.carrier.tensor (kets.bar A) (disjointUnion.obj (kets.bar B) (kets.bar C))).symm
          (Sum.inl (boundaryGeometry.carrier.map f z)))) (b.assoc A B C)
    simpa [boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident] using he
  · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor Y Z).symm.surjective z
    · have he := congrArg
        (fun t ↦ boundaryGeometry.carrier.map t
          ((boundaryGeometry.carrier.tensor (kets.bar A) (disjointUnion.obj (kets.bar B) (kets.bar C))).symm
            (Sum.inr ((boundaryGeometry.carrier.tensor (kets.bar B) (kets.bar C)).symm
              (Sum.inl (boundaryGeometry.carrier.map g z)))))) (b.assoc A B C)
      simpa [boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident] using he
    · have he := congrArg
        (fun t ↦ boundaryGeometry.carrier.map t
          ((boundaryGeometry.carrier.tensor (kets.bar A) (disjointUnion.obj (kets.bar B) (kets.bar C))).symm
            (Sum.inr ((boundaryGeometry.carrier.tensor (kets.bar B) (kets.bar C)).symm
              (Sum.inr (boundaryGeometry.carrier.map k z)))))) (b.assoc A B C)
      simpa [boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident] using he

end Wormholes.TracePairingData.BoundaryOps

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms₂ : Bordisms.{u,v,r} Closed Obj} {cylinders₂ : bordisms₂.Cylinders}
  {ht : cylinders₂.Thermal} {conjugation₁ : Conjugation cylinders₂} {boundaryOps : BoundaryOps.{i}
    (cylinders₂.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (conjugation₂ : ConjugationConvention boundaryGeometry)

/-- The transported conjugation tensorator satisfies associativity for ket bordisms. -/
theorem ketBordism_assoc (X Y Z : FormalBoundary Obj) :
    (ops conjugation₂).comp (conjugateIso conjugation₂ ((ops conjugation₂).reassoc X Y Z))
      ((ops conjugation₂).comp (mu conjugation₂ X ((source boundaryGeometry).disj Y Z))
        ((ops conjugation₂).pair ((ops conjugation₂).ident X.bar) (mu conjugation₂ Y Z))) =
    (ops conjugation₂).comp (mu conjugation₂ ((source boundaryGeometry).disj X Y) Z)
      ((ops conjugation₂).comp ((ops conjugation₂).pair (mu conjugation₂ X Y) ((ops conjugation₂).ident Z.bar))
        ((ops conjugation₂).reassoc X.bar Y.bar Z.bar)) := by
  change
    boundaryOps.comp
      (boundaryOps.comp (boundaryOps.ident _) (boundaryOps.comp
        (conjugation₂.ketLaws.iso (boundaryOps.reassoc (underlying bordisms₂ X) (underlying bordisms₂ Y)
          (underlying bordisms₂ Z)))
        (boundaryGeometry.action.inv (boundaryOps.ident _))))
      (boundaryOps.comp
        (boundaryOps.comp (conjugation₂.conjugation.conjugationTensorator (underlying bordisms₂ X)
          (bordisms₂.tensor.obj (underlying bordisms₂ Y) (underlying bordisms₂ Z)))
          (boundaryOps.pair (boundaryGeometry.action.inv (compare boundaryGeometry X))
            (boundaryGeometry.action.inv (boundaryOps.ident _))))
        (boundaryOps.pair (boundaryOps.ident (underlying bordisms₂ X.bar))
          (boundaryOps.comp (conjugation₂.conjugation.conjugationTensorator (underlying bordisms₂ Y)
            (underlying bordisms₂ Z))
            (boundaryOps.pair (boundaryGeometry.action.inv (compare boundaryGeometry Y))
              (boundaryGeometry.action.inv (compare boundaryGeometry Z)))))) =
    boundaryOps.comp
      (boundaryOps.comp (conjugation₂.conjugation.conjugationTensorator (bordisms₂.tensor.obj
        (underlying bordisms₂ X) (underlying bordisms₂ Y)) (underlying bordisms₂ Z))
        (boundaryOps.pair (boundaryGeometry.action.inv (boundaryOps.ident _)) (boundaryGeometry.action.inv
          (compare boundaryGeometry Z))))
      (boundaryOps.comp
        (boundaryOps.pair (boundaryOps.comp (conjugation₂.conjugation.conjugationTensorator
          (underlying bordisms₂ X) (underlying bordisms₂ Y))
          (boundaryOps.pair (boundaryGeometry.action.inv (compare boundaryGeometry X))
            (boundaryGeometry.action.inv (compare boundaryGeometry Y))))
          (boundaryOps.ident (underlying bordisms₂ Z.bar)))
        (boundaryOps.reassoc (underlying bordisms₂ X.bar) (underlying bordisms₂ Y.bar)
          (underlying bordisms₂ Z.bar)))
  rw [inv_ident, inv_ident, inv_ident, boundaryGeometry.carrier.ident_comp, boundaryGeometry.carrier.comp_ident]
  exact TracePairingData.BoundaryOps.ketBordism_assoc_transport conjugation₂.conjugation conjugation₂.ketLaws
    (boundaryGeometry.action.inv (compare boundaryGeometry X)) (boundaryGeometry.action.inv
      (compare boundaryGeometry Y)) (boundaryGeometry.action.inv (compare boundaryGeometry Z))

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
