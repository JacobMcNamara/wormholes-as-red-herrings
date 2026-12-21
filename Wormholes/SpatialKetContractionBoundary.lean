module

public import Wormholes.SpatialKetBraMaps
public import Wormholes.SpatialCylinderMatching
public import Wormholes.SpatialBordismUnion

/-!
# Boundaries in the contraction of two ket bordisms

For self-bordisms f and a of A, take |f⟩_Bord ⊔ a, with the
incoming ∅ ⊔ A identified with A. The outgoing components are
(A ⊔ Ā) ⊔ A. Compute the boundary maps before gluing to the
adjoint of a second bordism of this form.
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
local notation "emptyBoundary" => Boundary.empty Component
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation
variable {unionData : Union boundaryFunctor} {f g a c : BordismIsoClass boundaryFunctor hermitianData A A}

def triple (unionData : Union boundaryFunctor) (f a : BordismIsoClass boundaryFunctor hermitianData A A) :
    BordismIsoClass boundaryFunctor hermitianData A ((A.sum (conjugateBoundary A)).sum A) :=
  relabelIncoming hermitianData (Groupoid.inv (show A ⟶ (emptyBoundary).sum A from Boundary.unitL A))
    (unionData.tensor hermitianData (ketBordism hermitianData A A f) a)

include hermitianLaws in
theorem Unions.triple_out (hw : regionData.Unions unionData)
    {a₀ a₁ : ComponentMaps componentFunctor A M} {d e : ComponentMaps componentFunctor A Q}
    (hf : regionData.Represents forgetArrow f d e) (ha : regionData.Represents forgetArrow a a₀ a₁) :
    ∃ p : UnionCone Q M, regionData.Represents forgetArrow (relabelOutgoing hermitianData
      (BordismGluing.reverseThree hermitianData A) (triple unionData f a))
      (post componentFunctor a₀ p.rightMap) (forgetArrow.chainOut a₁ d e p) := by
  obtain ⟨p,hp⟩ := hw.tensor hf.ket ha
  rw [post_nil, post_join] at hp
  refine ⟨p,hp.unit_in.relabelOutgoing _ _ ?_⟩
  have ht : θ (conjugateBoundary A) ≫ θ (conjugateBoundary A) = 𝟙 (conjugateBoundary A) :=
    (hermitianData.family_laws hermitianLaws).square _
  rw [ForgetArrowOfTime.chainOut, pull_reverseThree, post_pull, ← pull_comp, ht, pull_id]

theorem Unions.triple_in (hw : regionData.Unions unionData) (hm : ConjugationDisjointUnion hermitianData.bar
    regionConjugation unionData)
    {u v : ComponentMaps componentFunctor A N} {s₀ s₁ : ComponentMaps componentFunctor A S}
    (hg : regionData.Represents forgetArrow (adjointBordism g) u v) (hc : regionData.Represents forgetArrow
      (adjointBordism c) s₀ s₁) :
    ∃ p : UnionCone N S, regionData.Represents forgetArrow (adjointBordism (triple unionData g c))
      (forgetArrow.chainIn u v s₀ p) (post componentFunctor s₁ p.rightMap) := by
  obtain ⟨p,hp⟩ := hw.tensor hg.bra hc
  rw [post_nil, post_join] at hp
  rw [triple, incoming_as_change, dagger_change, ← outgoing_as_change, dagger_tensor hermitianData
    hermitianLaws regionConjugation unionData hm]
  exact ⟨p,hp.unit_out⟩

end Realization

end Wormholes.Spatial.Germ.Outward
