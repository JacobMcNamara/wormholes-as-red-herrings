module

public import Wormholes.SpatialShortCylinderContraction

/-!
# The six-cylinder identity at the empty boundary

There are no outgoing components to permute. Cyclicity cancels the
changes of incoming boundary identification. The trace factors into
the two self-pairings for C_∅(r) and C_∅(2r), giving C_∅(6r) by the
semigroup law.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BordismGluing

open CategoryTheory

universe w u v i j c

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
  {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]
  {A B U : Boundary.{w} Component}

local notation "emptyBoundary" => Boundary.empty Component
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation

private theorem reverseThree_empty (hermitianData : Boundary.HermitianData Component) :
    reverseThree hermitianData (Boundary.empty.{w} Component) = 𝟙 _ := by
  apply Boundary.determined_by_origins
  rintro ((i | i) | i) <;> exact PEmpty.elim i

variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)
  (K : gluing.bordisms.Cylinders)

private theorem incoming_gram_str (u : A ⟶ U) (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    gluing.str (gluing.compose (adjointBordism (relabelIncoming hermitianData u f))
      (relabelIncoming hermitianData u f)) = gluing.str (gluing.compose (adjointBordism f) f) := by
  have hd : adjointBordism (relabelIncoming hermitianData u f) = relabelOutgoing hermitianData u
    (adjointBordism f) := by
    rw [incoming_as_change, dagger_change, outgoing_as_change]
  rw [hd, gluing.cyclic, gluing.comp_relabel, gluing.cyclic]

private theorem str_tensor_gram {V : Boundary.{w} Component} (f : BordismIsoClass boundaryFunctor hermitianData
    A B) (g : BordismIsoClass boundaryFunctor hermitianData U V) :
    gluing.str (gluing.compose (adjointBordism (unionData.tensor hermitianData f g))
      (unionData.tensor hermitianData f g)) =
      gluing.str (gluing.compose (adjointBordism f) f) * gluing.str (gluing.compose (adjointBordism g) g) := by
  rw [dagger_tensor hermitianData hermitianLaws regionConjugation unionData
    gluing.conjugationDisjointUnion, ← gluing.interchange, gluing.str_pair]

private theorem cyl_gram (r : ℝ) (hr : 0 < r) :
    gluing.compose (adjointBordism (K.cyl emptyBoundary r)) (K.cyl emptyBoundary r) = K.cyl emptyBoundary
      (r+r) := by
  change gluing.bordisms.comp (gluing.bordisms.dag (K.cyl emptyBoundary r)) (K.cyl emptyBoundary r) = _
  rw [K.cyl_pos _ _ hr, K.cyl_pos _ _ (add_pos hr hr), K.reflect, K.append]

theorem six_empty (r : ℝ) (hr : 0 < r) :
    gluing.six K emptyBoundary r = K.cyl emptyBoundary (6*r) := by
  have hb (f : BordismIsoClass boundaryFunctor hermitianData emptyBoundary emptyBoundary) :
      gluing.closed (gluing.compose (adjointBordism (ketBordism hermitianData emptyBoundary emptyBoundary f))
        (ketBordism hermitianData emptyBoundary emptyBoundary f)) = gluing.closed (gluing.compose
        (adjointBordism f) f) :=
    (gluing.ketBordism_pairing f f).trans (gluing.ordinaryTrace_empty _)
  apply gluing.closed.injective
  rw [six, reverseThree_empty, outgoing_id, three, ← gluing.str_empty, gluing.incoming_gram_str]
  erw [gluing.str_tensor_gram, gluing.str_empty, gluing.str_empty, hb, ← gluing.closed_compose,
    gluing.cyl_gram K r hr, gluing.cyl_gram K (r+r) (add_pos hr hr)]
  apply congrArg gluing.closed
  have h₂ := add_pos hr hr
  have h₄ := add_pos h₂ h₂
  rw [show 6*r = (r+r)+((r+r)+(r+r)) by ring, K.cyl_pos _ _ h₂, K.cyl_pos _ _ h₄,
    K.cyl_pos _ _ (add_pos h₂ h₄)]
  exact (K.append emptyBoundary _ _ h₂ h₄).symm

end Wormholes.Spatial.Germ.Outward.BordismGluing
