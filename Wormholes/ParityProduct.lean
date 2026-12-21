module

public import Wormholes.IntrinsicParity
public import Wormholes.ProjectorProduct

/-!
# Intrinsic twist scalars on product summands

A represented subprojection inherits a scalar twist from its parent.
The monoidal twist law multiplies the scalars of two tensor factors,
so every represented summand of their projection product has that scalar.
These are statements about regular Hilbert arrows, without a QFT realization.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets}
  (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds)

/-- A represented subprojection inherits the scalar action of a natural
twist on a representative of the containing projection. -/
theorem subprojector_twist {A : Obj}
    (hnat : ∀ (X : Obj) (f : bordisms.Hom A A) (g : bordisms.Hom X A),
      boundaryOps.post (boundaryOps.twist A) (bordisms.comp f g) = bordisms.comp f (boundaryOps.post
        (boundaryOps.twist A) g))
    {leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction A A}
      (hp : IsProjector partitionFunction traceFolds leftFamily₁) (hq : IsProjector partitionFunction
      traceFolds leftFamily₂)
    (hqp : Under leftFamily₂ leftFamily₁) (a b : bordisms.HSHom partitionFunction A A)
    (ha : regularL partitionFunction traceFolds a = leftFamily₁) (hb : regularL partitionFunction traceFolds
      b = leftFamily₂)
    {e : ℂ} (he : ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a = e • a) :
    ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) b = e • b := by
  have hcut : leftFamily₂ A a = b :=
    regularL_injective partitionFunction traceFolds cylinders
      ((projector_subvector partitionFunction traceFolds hq hqp hp ha).trans hb.symm)
  have h := ketBoundaryIsos.postUnitary_natural_compose partitionFunction traceFolds (boundaryOps.twist A)
    hnat b a
  change ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A)
    (regularL partitionFunction traceFolds b A a) =
    regularL partitionFunction traceFolds b A (ketBoundaryIsos.postUnitary partitionFunction A
      (boundaryOps.twist A) a) at h
  rw [hb, hcut, he, map_smul, hcut] at h
  exact h

/-- Under the monoidal boundary twist law, completed tensor representatives
have the product of the twist eigenvalues of their factors. -/
theorem twist_tensor {A B : Obj}
    (htwist : boundaryOps.twist (disjointUnion.obj A B) = boundaryOps.pair (boundaryOps.twist A)
      (boundaryOps.twist B))
    (hpair : ∀ (f : bordisms.Hom A A) (g : bordisms.Hom B B),
      boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.twist B)) (disjointUnion.pair f g) =
        disjointUnion.pair (boundaryOps.post (boundaryOps.twist A) f) (boundaryOps.post (boundaryOps.twist B) g))
    (a : bordisms.HSHom partitionFunction A A) (b : bordisms.HSHom partitionFunction B B) {e₁ e₂ : ℂ}
    (ha : ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a = e₁ • a)
    (hb : ketBoundaryIsos.postUnitary partitionFunction B (boundaryOps.twist B) b = e₂ • b) :
    ketBoundaryIsos.postUnitary partitionFunction (disjointUnion.obj A B)
      (boundaryOps.twist (disjointUnion.obj A B)) (disjointUnion.tensor partitionFunction A A B B a b) =
      (e₁ * e₂) • disjointUnion.tensor partitionFunction A A B B a b := by
  rw [htwist, ketBoundaryIsos.postUnitary_tensor partitionFunction _ _ hpair, ha, hb]
  simp only [map_smul, smul_apply, smul_smul, mul_comm e₂ e₁]

/-- Every regular representative of a summand of a projection product has
twist scalar `e₁ * e₂`. In particular this applies to each simple fusion
summand; simplicity is unnecessary for the inheritance argument. -/
theorem product_summand_twist (hL : ketBoundaryIsos.partialComposition.Gluing) {A B : Obj}
    (htwist : boundaryOps.twist (disjointUnion.obj A B) = boundaryOps.pair (boundaryOps.twist A)
      (boundaryOps.twist B))
    (hpair : ∀ (f : bordisms.Hom A A) (g : bordisms.Hom B B),
      boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.twist B)) (disjointUnion.pair f g) =
        disjointUnion.pair (boundaryOps.post (boundaryOps.twist A) f) (boundaryOps.post (boundaryOps.twist B) g))
    (hnat : ∀ (X : Obj) (f : bordisms.Hom (disjointUnion.obj A B) (disjointUnion.obj A B))
      (g : bordisms.Hom X (disjointUnion.obj A B)),
      boundaryOps.post (boundaryOps.twist (disjointUnion.obj A B)) (bordisms.comp f g) =
        bordisms.comp f (boundaryOps.post (boundaryOps.twist (disjointUnion.obj A B)) g))
    {leftFamily₁ : bordisms.LeftFamily partitionFunction A A} {leftFamily₂ :
      bordisms.LeftFamily partitionFunction B B}
    {leftFamily₃ : bordisms.LeftFamily partitionFunction (disjointUnion.obj A B) (disjointUnion.obj A B)}
    (hp : IsProjector partitionFunction traceFolds leftFamily₁) (hq : IsProjector partitionFunction traceFolds
      leftFamily₂) (hr : IsProjector partitionFunction traceFolds leftFamily₃)
    (hunder : Under leftFamily₃ (ketBoundaryIsos.partialComposition.product partitionFunction leftFamily₁
      leftFamily₂))
    (a : bordisms.HSHom partitionFunction A A) (b : bordisms.HSHom partitionFunction B B)
    (c : bordisms.HSHom partitionFunction (disjointUnion.obj A B) (disjointUnion.obj A B))
    (ha : regularL partitionFunction traceFolds a = leftFamily₁) (hb : regularL partitionFunction traceFolds
      b = leftFamily₂) (hc : regularL partitionFunction traceFolds c = leftFamily₃)
    {e₁ e₂ : ℂ}
    (hea : ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a = e₁ • a)
    (heb : ketBoundaryIsos.postUnitary partitionFunction B (boundaryOps.twist B) b = e₂ • b) :
    ketBoundaryIsos.postUnitary partitionFunction (disjointUnion.obj A B)
      (boundaryOps.twist (disjointUnion.obj A B)) c = (e₁ * e₂) • c := by
  exact ketBoundaryIsos.subprojector_twist partitionFunction traceFolds hnat
    (ketBoundaryIsos.partialComposition.product_isProjector partitionFunction traceFolds cylinders hL hp hq)
      hr hunder
    (disjointUnion.tensor partitionFunction A A B B a b) c
    (ketBoundaryIsos.partialComposition.product_represented partitionFunction traceFolds hL a b ha hb) hc
    (ketBoundaryIsos.twist_tensor partitionFunction htwist hpair a b hea heb)

/-- On a nonzero represented projection a twist scalar is unique. Combined
with `product_summand_twist`, this identifies the scalar of a simple fusion
summand with the product of the two input scalars. -/
theorem twist_scalar_unique {A : Obj} {leftFamily₁ : bordisms.LeftFamily partitionFunction A A}
    (hp : leftFamily₁ ≠ 0)
    (a : bordisms.HSHom partitionFunction A A) (ha : regularL partitionFunction traceFolds a = leftFamily₁)
      {e e' : ℂ}
    (he : ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a = e • a)
    (he' : ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist A) a = e' • a) : e = e' := by
  have hane : a ≠ 0 := by
    intro hz
    apply hp
    rw [← ha, hz]
    funext X
    simp [regularL]
  exact smul_left_injective ℂ hane (he.symm.trans he')

end Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos
