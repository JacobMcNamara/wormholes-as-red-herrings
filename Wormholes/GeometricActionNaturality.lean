module

public import Wormholes.GeometricAction
public import Wormholes.FusionParity
public import Wormholes.KetNaturality

/-!
# Naturality of geometric boundary actions

The geometric squares change the labels of a single bordism on its two
boundaries. Changing the identification of the common boundary gives the corresponding identities
with any incoming bordism. Involutive relabelings also give the dagger
identities needed to close the swap.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} (boundaryOps : BoundaryOps.{i} kets)

/-- Twisting both boundary labels preserves an arrow. -/
def TwistNatural : Prop :=
  ∀ {A B} (f : bordisms.Hom A B), boundaryOps.post (boundaryOps.twist B)
    (boundaryOps.pre (boundaryOps.twist A) f) = f

/-- Exchanging both boundary labels exchanges the two disjoint arrows. -/
def SwapNatural : Prop :=
  ∀ {A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E),
    boundaryOps.post (boundaryOps.swap B E) (boundaryOps.pre (boundaryOps.swap A C) (disjointUnion.pair f g)) =
      disjointUnion.pair g f

/-- Reassociating disjoint arrows amounts to relabeling their boundaries. -/
def AssocNatural : Prop :=
  ∀ {A B C E Y W} (f : bordisms.Hom A B) (g : bordisms.Hom C E) (a : bordisms.Hom Y W),
    boundaryOps.post (boundaryOps.assoc B E W) (boundaryOps.pre (boundaryOps.assoc A C Y)
      (disjointUnion.pair (disjointUnion.pair f g) a)) =
      disjointUnion.pair f (disjointUnion.pair g a)

variable {boundaryOps}

/-- Naturality of C ⊔ X̄ ≅ (X ⊔ C̄)̄ with respect to disjoint unions
of bordisms. This will follow from monoidal conjugation. -/
def KetBoundaryIsos.ConjugateKetBoundaryNatural (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing₁ :
    boundaryOps.Gluing) : Prop :=
  ∀ {C E Y W} (g : bordisms.Hom C E) (a : bordisms.Hom Y W),
    boundaryOps.post (ketBoundaryIsos.toConjugateKetBoundary Y E)
      (boundaryOps.pre (ketBoundaryIsos.toConjugateKetBoundary W C) (disjointUnion.pair g (bordisms.dag
      (gluing₁.conj a)))) =
      bordisms.dag (gluing₁.conj (disjointUnion.pair a (bordisms.dag (gluing₁.conj g))))

namespace BoundaryAction

variable (L : boundaryOps.BoundaryAction)

include L

theorem pre_ident {A B : Obj} (f : bordisms.Hom A B) : boundaryOps.pre (boundaryOps.ident A) f = f := by
  rw [pre, L.ident, bordisms.invol]

theorem post_invol {A X : Obj} (u : boundaryOps.Iso A A) (hu : boundaryOps.comp u u = boundaryOps.ident A)
    (f : bordisms.Hom X A) : boundaryOps.post u (boundaryOps.post u f) = f := by
  rw [← L.comp, hu, L.ident]

theorem swapCoherence
    (htw : ∀ A, boundaryOps.comp (boundaryOps.twist A) (boundaryOps.twist A) = boundaryOps.ident A)
    (hsw : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (htn : boundaryOps.TwistNatural) (hsn : boundaryOps.SwapNatural) :
    boundaryOps.SwapCoherence where
  invol A _ f := L.post_invol _ (htw A) f
  twist_dag := by
    intro A f
    apply (L.post_equiv (boundaryOps.twist A)).injective
    rw [L.post_invol _ (htw A)]
    have h := htn (bordisms.dag f)
    rw [pre, bordisms.invol] at h
    exact h.symm
  twist_comp _ _ f g := L.natural (htn f) g
  twisted := by
    intro A f g
    rw [twistedSwap, L.comp, L.pair, L.ident]
  swap_dag := by
    intro A f g
    apply (L.post_equiv (boundaryOps.swap A A)).injective
    rw [L.post_invol _ (hsw A A)]
    have h := hsn (bordisms.dag f) (bordisms.dag g)
    rw [pre, disjointUnion.dagger, bordisms.invol, bordisms.invol] at h
    exact h

theorem twistLaws (htn : boundaryOps.TwistNatural)
    (hp : ∀ A B, boundaryOps.twist (disjointUnion.obj A B) = boundaryOps.pair (boundaryOps.twist A)
      (boundaryOps.twist B))
    (he : boundaryOps.twist spatial.empty = boundaryOps.ident spatial.empty) :
    boundaryOps.TwistLaws where
  natural _ _ _ f g := L.natural (htn f) g
  pair := hp
  empty := he

theorem unitorLaws
    (hl : ∀ {A B} (f : bordisms.Hom A B),
      boundaryOps.post (boundaryOps.unitL B) (boundaryOps.pre (boundaryOps.unitL A) f) = disjointUnion.pair
        (spatial.closed.symm 1) f)
    (hr : ∀ {A B} (f : bordisms.Hom A B),
      boundaryOps.post (boundaryOps.unitR B) (boundaryOps.pre (boundaryOps.unitR A) f) = disjointUnion.pair f
        (spatial.closed.symm 1)) :
    boundaryOps.UnitorLaws where
  left f x := L.natural (hl f) x
  right f x := L.natural (hr f) x

theorem coherent (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing₂ : boundaryOps.Gluing)
    (hc : ∀ A B r, 0 < r → cylinders.cyl (disjointUnion.obj A B) r = disjointUnion.pair (cylinders.cyl A r)
      (cylinders.cyl B r))
    (hs : boundaryOps.SwapNatural) (ha : boundaryOps.AssocNatural)
      (hm : ketBoundaryIsos.ConjugateKetBoundaryNatural gluing₂) :
    ketBoundaryIsos.Coherent gluing₂ where
  cylinder := hc
  swap f g x := L.natural (hs f g) x
  assoc f g a x := L.natural (ha f g a) x
  conjugateKetBoundary_naturality := by
    intro X A B C E Y W f g a x
    refine L.natural ?_ x
    rw [L.pre_pair, L.pair, L.pre_ident, L.ident, hm g a]

end BoundaryAction
end Wormholes.TracePairingData.BoundaryOps
