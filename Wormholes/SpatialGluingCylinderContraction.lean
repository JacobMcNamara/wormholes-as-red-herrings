module

public import Wormholes.SpatialCylinderContractionGluing
public import Wormholes.SpatialContractionComponents

/-!
# The cylinder contraction from gluing

For four self-bordisms of A the boundary pushouts identify the
contraction with a composite of the four bordisms, two with
daggers. For cylinders with parameters r, r, 2r and 2r the composite
is C_A(6r). This supplies the short-cylinder identity used below.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

namespace Realization

variable {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation

universe z
variable {unionData : Union boundaryFunctor} {Closed : Type z} [Star Closed] [CommMonoid Closed]
  {gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed}

def Gluing (regionData : Realization boundaryFunctor componentFunctor) (forgetArrow :
    ForgetArrowOfTime hermitianData componentFunctor) (gluing : BordismGluing hermitianData hermitianLaws
    regionConjugation unionData Closed) : Prop :=
  ∀ {A B X} (g : BordismIsoClass boundaryFunctor hermitianData B X) (f : BordismIsoClass boundaryFunctor
    hermitianData A B), regionData.IsComposite forgetArrow g f (gluing.compose g f)

namespace Gluing

variable (h : regionData.Gluing forgetArrow gluing) (hu : regionData.Unions unionData)

theorem closure (h : regionData.Gluing forgetArrow gluing) : regionData.ClosedUnderGluing forgetArrow :=
  fun g f => ⟨gluing.compose g f,h g f⟩

theorem compose_eq (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    ClosedUnderGluing.compose h.closure g f = gluing.compose g f :=
  (ClosedUnderGluing.compose_eq_iff h.closure).mpr (h g f)

include h hu

theorem straighten (f g a c : BordismIsoClass boundaryFunctor hermitianData A A) :
    gluing.compose (adjointBordism (triple unionData g c)) (relabelOutgoing hermitianData
      (BordismGluing.reverseThree hermitianData A) (triple unionData f a)) =
      gluing.compose (adjointBordism c) (gluing.compose (gluing.compose f (adjointBordism g)) a) :=
  IsComposite.straighten hu gluing.conjugationDisjointUnion (h _ _) (h _ _) (h _ _) (h _ _)

variable (K : gluing.bordisms.Cylinders)

theorem six (A : Boundary.{w} Component) (r : ℝ) (hr : 0 < r) :
    gluing.six K A r = K.cyl A (6*r) := by
  refine (h.straighten hu (A := A) (K.cyl A r) (K.cyl A r)
    (K.cyl A (r+r)) (K.cyl A (r+r))).trans ?_
  let B := gluing.bordisms
  have hr' := add_pos hr hr
  have hr'' := add_pos hr' hr'
  change B.comp (B.dag (K.cyl A (r+r)))
    (B.comp (B.comp (K.cyl A r) (B.dag (K.cyl A r))) (K.cyl A (r+r))) = _
  rw [show 6*r = r+r+((r+r)+(r+r)) by ring, K.cyl_pos _ _ hr, K.cyl_pos _ _ hr',
    K.cyl_pos _ _ (add_pos hr' hr'')]
  erw [K.reflect, K.reflect, ← K.append, ← K.append, ← K.append]

theorem shortCylinderContraction : gluing.ShortCylinderContraction K :=
  fun A ε hε => ⟨ε/2, half_pos hε, half_lt_self hε, h.six hu K A _ (half_pos hε)⟩

theorem cylinderContractions [TopologicalSpace Closed] (ht : K.Thermal) (hc : gluing.Stable K)
    (hp : gluing.Coherent) :
    Bordisms.CylinderContractions (gluing.geometry K ht hc hp) :=
  (gluing.local_iff_tests K ht hc hp).mp (h.shortCylinderContraction hu K)

end Gluing

end Realization

end Wormholes.Spatial.Germ.Outward
