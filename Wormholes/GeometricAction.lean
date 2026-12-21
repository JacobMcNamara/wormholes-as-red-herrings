module

public import Wormholes.FrontNaturality

/-!
# Changing boundary identifications and gluing

The dagger relates the incoming and outgoing actions. Changing
both identifications at a common boundary by the same isomorphism
does not affect gluing. Cutting off a short cylinder shows that
the two actions commute on any bordism.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

/-- The action of boundary isomorphisms. The final two laws concern
gluing at another boundary and at the boundary whose identification
has changed. -/
structure BoundaryAction (boundaryOps : BoundaryOps.{i} kets) where
  inv : ∀ {A B}, boundaryOps.Iso A B → boundaryOps.Iso B A
  inv_comp : ∀ {A B} (u : boundaryOps.Iso A B), boundaryOps.comp (inv u) u = boundaryOps.ident A
  comp_inv : ∀ {A B} (u : boundaryOps.Iso A B), boundaryOps.comp u (inv u) = boundaryOps.ident B
  ident : ∀ {X A} (x : bordisms.Hom X A), boundaryOps.post (boundaryOps.ident A) x = x
  comp : ∀ {X A B C} (u : boundaryOps.Iso B C) (v : boundaryOps.Iso A B) (x : bordisms.Hom X A),
    boundaryOps.post (boundaryOps.comp u v) x = boundaryOps.post u (boundaryOps.post v x)
  pair : ∀ {A B C E X Y} (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E)
      (x : bordisms.Hom X A) (y : bordisms.Hom Y C),
    boundaryOps.post (boundaryOps.pair u v) (disjointUnion.pair x y) = disjointUnion.pair (boundaryOps.post
      u x) (boundaryOps.post v y)
  post_comp : ∀ {A B C E} (u : boundaryOps.Iso C E) (f : bordisms.Hom B C) (g : bordisms.Hom A B),
    bordisms.comp (boundaryOps.post u f) g = boundaryOps.post u (bordisms.comp f g)
  /-- Composition (3.2) is independent of a simultaneous change of the
  boundary identification on both bordisms along the common boundary. -/
  comp_relabel : ∀ {A B C E} (u : boundaryOps.Iso A B) (f : bordisms.Hom A E) (g : bordisms.Hom C A),
    bordisms.comp (boundaryOps.pre u f) (boundaryOps.post u g) = bordisms.comp f g

namespace BoundaryAction

variable {boundaryOps : BoundaryOps.{i} kets} (L : boundaryOps.BoundaryAction)
  {A B C E X Y : Obj}

include L

theorem post_inv_post (u : boundaryOps.Iso A B) (f : bordisms.Hom X A) :
    boundaryOps.post (L.inv u) (boundaryOps.post u f) = f := by
  rw [← L.comp, L.inv_comp, L.ident]

theorem post_post_inv (u : boundaryOps.Iso A B) (f : bordisms.Hom X B) :
    boundaryOps.post u (boundaryOps.post (L.inv u) f) = f := by
  rw [← L.comp, L.comp_inv, L.ident]

theorem post_equiv (u : boundaryOps.Iso B C) : Function.Bijective (boundaryOps.post (A := A) u) :=
  ⟨(Function.LeftInverse.injective (L.post_inv_post u)),
    (Function.RightInverse.surjective (L.post_post_inv u))⟩

theorem pre_equiv (u : boundaryOps.Iso A B) : Function.Bijective (boundaryOps.pre (C := C) u) := by
  have hl {X Y : Obj} : Function.Bijective (bordisms.dag (A := X) (B := Y)) :=
    ⟨Function.LeftInverse.injective bordisms.invol, Function.RightInverse.surjective bordisms.invol⟩
  exact hl.comp ((L.post_equiv u).comp hl)

theorem pre_comp (u : boundaryOps.Iso A B) (v : boundaryOps.Iso X A) (f : bordisms.Hom X C) :
    boundaryOps.pre (boundaryOps.comp u v) f = boundaryOps.pre u (boundaryOps.pre v f) := by
  unfold pre
  rw [L.comp, bordisms.invol]

theorem pre_pair (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E) (f : bordisms.Hom A X)
    (g : bordisms.Hom C Y) :
    boundaryOps.pre (boundaryOps.pair u v) (disjointUnion.pair f g) = disjointUnion.pair (boundaryOps.pre u f)
      (boundaryOps.pre v g) := by
  unfold pre
  rw [disjointUnion.dagger, L.pair, disjointUnion.dagger]

theorem comp_pre (u : boundaryOps.Iso A B) (f : bordisms.Hom C E) (g : bordisms.Hom A C) :
    bordisms.comp f (boundaryOps.pre u g) = boundaryOps.pre u (bordisms.comp f g) := by
  unfold pre
  rw [bordisms.reverse, ← L.post_comp, bordisms.reverse, bordisms.invol]

/-- The two boundary actions commute on every arrow, since every arrow
can be cut into two pieces. -/
theorem post_pre (u : boundaryOps.Iso C E) (v : boundaryOps.Iso A B) (f : bordisms.Hom A C) :
    boundaryOps.post u (boundaryOps.pre v f) = boundaryOps.pre v (boundaryOps.post u f) := by
  obtain ⟨r, _, g, rfl⟩ := cylinders.cut f
  rw [← L.comp_pre, ← L.post_comp, ← L.post_comp, L.comp_pre]

/-- Changing the incoming identification by u has the same effect in a gluing as changing the outgoing one by u⁻¹. -/
theorem pre_slide (u : boundaryOps.Iso A B) (f : bordisms.Hom A E) (g : bordisms.Hom C B) :
    bordisms.comp (boundaryOps.pre u f) g = bordisms.comp f (boundaryOps.post (L.inv u) g) := by
  have h := L.comp_relabel u f (boundaryOps.post (L.inv u) g)
  rw [L.post_post_inv] at h
  exact h

theorem post_slide (u : boundaryOps.Iso A B) (f : bordisms.Hom B E) (g : bordisms.Hom C A) :
    bordisms.comp f (boundaryOps.post u g) = bordisms.comp (boundaryOps.pre (L.inv u) f) g := by
  have h := L.comp_relabel (L.inv u) f (boundaryOps.post u g)
  rw [L.post_inv_post] at h
  exact h.symm

theorem tracePairing_post (u : boundaryOps.Iso B C) (f g : bordisms.Hom A B) :
    bordisms.tracePairing (boundaryOps.post u f) (boundaryOps.post u g) = bordisms.tracePairing f g := by
  have h := L.comp_relabel u (bordisms.dag f) g
  unfold pre at h
  rw [bordisms.invol] at h
  exact congrArg bordisms.bordismTrace h

/-- A simultaneous change of input and output labels can be applied in
the presence of an arbitrary bordism at the input. -/
theorem natural {u : boundaryOps.Iso A B} {v : boundaryOps.Iso C E} {f : bordisms.Hom A C} {g : bordisms.Hom B E}
    (h : boundaryOps.post v (boundaryOps.pre u f) = g) (x : bordisms.Hom X A) :
    boundaryOps.post v (bordisms.comp f x) = bordisms.comp g (boundaryOps.post u x) := by
  rw [← L.comp_relabel u f x, ← L.post_comp, h]

theorem posts (har : ∀ A B C,
    boundaryOps.comp (boundaryOps.assoc A B C) (boundaryOps.reassoc A B C) = boundaryOps.ident
      (disjointUnion.obj A (disjointUnion.obj B C))) :
    boundaryOps.PostLaws where
  ident := L.ident
  comp := L.comp
  pair := L.pair
  assoc_reassoc := by
    intro X A B C x
    rw [← L.comp, har, L.ident]

/-- Partial duality also uses the isomorphism from C ⊔ X̄ to the conjugate
of X ⊔ C̄. The action on boundary identifications supplies the remaining laws. -/
def ketBoundaryIsos (L : boundaryOps.BoundaryAction)
    (toConjugateKetBoundary : ∀ X C, boundaryOps.Iso (disjointUnion.obj C (kets.bar X))
      (kets.bar (disjointUnion.obj X (kets.bar C)))) :
    boundaryOps.KetBoundaryIsos where
  post_equiv := L.post_equiv
  tracePairing_post := L.tracePairing_post
  toConjugateKetBoundary := toConjugateKetBoundary

end BoundaryAction
end Wormholes.TracePairingData.BoundaryOps
