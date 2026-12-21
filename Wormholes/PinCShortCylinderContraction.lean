module

public import Wormholes.PinCTwistExtension
public import Wormholes.SpatialContractionComponents

/-!
# Recognizing the six-piece cylinder on the actual boundary covers

The two triples can be glued at arbitrarily small scales. The comparison
to a single straight cylinder has to be an interior isomorphism. Only
its action on the oriented boundary covers with normal needs to be tested.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

open TracePairingData Wormholes.Spatial
open Wormholes.Spatial.Germ.Outward

universe w c k s y z

variable {d : Axis L} {RegionIndex : Type k} [Groupoid.{s} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d)}
  {regionConjugation : RegionConjugation boundaryFunctor (Boundary.map (bar d))}
    {W : Outward.Union boundaryFunctor}
  {Closed : Type c} [Star Closed] [CommMonoid Closed]
  (gluing : BordismGluing (boundaryData d) (hermitianLaws d) regionConjugation W Closed)
    (K : gluing.bordisms.Cylinders)

local notation "𝓕" => inducedBoundaryMap (V := V) (b := b) d

def CoverAt (A : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d)) : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ (r : ℝ) (_ : 0 < r) (_ : r < ε) (X Y : RegionIndex)
      (u : A.sum ((boundaryData d).dual A) ⟶ boundaryFunctor.obj X)
      (v : A.sum ((boundaryData d).dual A) ⟶ boundaryFunctor.obj Y) (f : X ⟶ Y),
      present X u = gluing.six K A r ∧ present Y v = K.cyl A (6*r) ∧
        (𝓕).map u ≫ (𝓕).map (boundaryFunctor.map f) = (𝓕).map v

theorem cover_iff_at (A : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d)) :
    CoverAt gluing K A ↔ gluing.ShortAt K A := by
  constructor
  · intro h ε hε
    obtain ⟨r,hr,hε',X,Y,u,v,f,hu,hv,hf⟩ := h ε hε
    rw [← (𝓕).map_comp] at hf
    exact ⟨r,hr,hε',hu.symm.trans ((present_eq.mpr
      ⟨f, (𝓕).map_injective hf⟩).trans hv)⟩
  · intro h ε hε
    obtain ⟨r,hr,hε',he⟩ := h ε hε
    obtain ⟨X,u,hu⟩ := presentation (gluing.six K A r)
    obtain ⟨Y,v,hv⟩ := presentation (K.cyl A (6*r))
    obtain ⟨f,hf⟩ := present_eq.mp (hu.trans (he.trans hv.symm))
    exact ⟨r,hr,hε',X,Y,u,v,f,hu,hv,by rw [← (𝓕).map_comp, hf]⟩

def CoverPieces : Prop :=
  ∀ X : CollarWithReflections.{r,l,u,v,m,j,a} V b d, CoverAt gluing K (Boundary.singleton X)

variable [TopologicalSpace Closed] (ht : K.Thermal) (hc : gluing.Stable K) (h : gluing.Coherent)

theorem cover_iff_tests :
    CoverPieces gluing K ↔ Bordisms.CylinderContractions (gluing.geometry K ht hc h) := by
  rw [← gluing.pieces_iff_tests K ht hc h]
  exact forall_congr' fun X => cover_iff_at gluing K (Boundary.singleton X)

end Wormholes.PinPlus.PinC.CollarWithReflections
