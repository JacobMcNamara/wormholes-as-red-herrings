module

public import Wormholes.FormalConjugateRestrict
public import Wormholes.FormalConjugateGeometry

/-!
# Every QFT on formal boundaries is canonically isomorphic to a lifted theory
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h h'

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

namespace ConjugationConvention.FormalBoundary

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction :
  PartitionFunction bordisms.reflection} (𝒵₂ : FunctorialQFT.{h} boundaryOps partitionFunction)
    {X Y D : FormalBoundary Obj}

/-- Identify X with `direct (underlying bordisms X)` using the identity on the underlying manifold. -/
def forget (X : FormalBoundary Obj) : (ops conjugation₂).Iso X (direct (underlying bordisms X)) :=
    boundaryOps.ident (underlying bordisms X)

theorem forget_pair (X Y : FormalBoundary Obj) :
    (ops conjugation₂).pair (forget conjugation₂ X) (forget conjugation₂ Y) =
      (ops conjugation₂).ident ((source boundaryGeometry).disj X Y) :=
  boundaryGeometry.carrier.pair_ident _ _

theorem forget_iso (u : (ops conjugation₂).Iso X Y) :
    (ops conjugation₂).comp (forget conjugation₂ Y) u =
      (ops conjugation₂).comp (show (ops conjugation₂).Iso (direct (underlying bordisms X))
        (direct (underlying bordisms Y)) from u)
        (forget conjugation₂ X) :=
  (boundaryGeometry.carrier.ident_comp u).trans (boundaryGeometry.carrier.comp_ident u).symm

theorem forget_hom (f : (source boundaryGeometry).Hom X Y) :
    (ops conjugation₂).post (forget conjugation₂ Y) ((ops conjugation₂).pre (forget conjugation₂ X) f) =
      (show (source boundaryGeometry).Hom (direct (underlying bordisms X))
        (direct (underlying bordisms Y)) from f) := by
  change boundaryOps.post (boundaryOps.ident _) (boundaryOps.pre (boundaryOps.ident _) f) = f
  erw [boundaryGeometry.action.pre_ident, boundaryGeometry.action.ident]

variable (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) (partition boundaryGeometry partitionFunction))

/-- The unitary comparison is natural for non-unital morphisms and all
boundary arrows. Its tensor component is the identity because disjoint
unions have direct labels. -/
def forgetIso : 𝒵₁.Iso (lift conjugation₂ (restrict conjugation₂ 𝒵₁)) := by
  refine ⟨fun X => 𝒵₁.map (forget conjugation₂ X), ?_, ?_, ?_, ?_, ?_⟩
  · exact 𝒵₁.ident (direct bordisms.empty) _
  · intro X Y f x
    have h := 𝒵₁.post (forget conjugation₂ Y) ((ops conjugation₂).pre (forget conjugation₂ X) f)
      (𝒵₁.map (forget conjugation₂ X) x)
    erw [forget_hom, 𝒵₁.pre_apply] at h
    exact h.symm
  · intro X Y u x
    have h := 𝒵₁.comp (forget conjugation₂ Y) u x
    erw [forget_iso, 𝒵₁.comp] at h
    exact h.symm
  · intro X x
    exact (𝒵₁.even_map (forget conjugation₂ X) x).symm
  · intro X Y x y
    have h := 𝒵₁.pair (forget conjugation₂ X) (forget conjugation₂ Y) x y
    rw [forget_pair] at h
    exact h

theorem forgetIso_direct (A : Obj) (x : 𝒵₁.evolution.stateSpace (direct A)) :
    (forgetIso conjugation₂ 𝒵₁).val (direct A) x = x := 𝒵₁.ident (direct A) x

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
