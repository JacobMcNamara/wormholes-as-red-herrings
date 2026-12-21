module

public import Wormholes.SpatialKetBraMaps
public import Wormholes.SpatialBordismUnion
public import Wormholes.SpatialGluingKetBordism
public import Wormholes.SpatialGluing
public import Wormholes.SpatialOutwardTranspose

/-!
# The ket bordism of a composite

For f : A ⟶ B, x : B ⟶ X and g : X ⟶ Y, the identification
(3.31) gives

    |g ∘ x ∘ f⟩_Bord = (g ⊔ (f̄)†) ∘ |x⟩_Bord.

Both sides glue the same regions. To compare their boundary
maps we use the formula for (f̄)† and naturality of θ.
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

theorem Represents.reversed {x : BordismIsoClass boundaryFunctor hermitianData A B}
    {a : ComponentMaps componentFunctor A M} {d : ComponentMaps componentFunctor B M}
    (h : regionData.Represents forgetArrow x a d) :
    regionData.Represents forgetArrow (reverse hermitianData A B x) (forgetArrow.incoming d)
      (forgetArrow.incoming a) := by
  refine RepresentsOutgoing.relabelBoundary h (reverseMap hermitianData A B) _ ?_
  rw [reverseMap, pull_comp, pull_pair, pull_id, forgetArrow.incoming_twice, ← pull_comp,
    Boundary.HermitianData.eta, eqToHom_trans, eqToHom_refl, pull_id, pull_swap]

theorem Represents.transposed (he : TwistExtends boundaryFunctor hermitianData)
    {x : BordismIsoClass boundaryFunctor hermitianData A B}
    {a : ComponentMaps componentFunctor A M} {d : ComponentMaps componentFunctor B M}
      (h : regionData.Represents forgetArrow x a d) :
    regionData.Represents forgetArrow (adjointBordism (bar hermitianData hermitianLaws regionConjugation x))
      (forgetArrow.pullRhoInv B M d) (forgetArrow.pullRhoInv A M a) := by
  rw [dagger_bar_transpose hermitianData hermitianLaws regionConjugation he, ← outgoing_incoming]
  exact (h.reversed.relabelIncoming _ _ (forgetArrow.pull_invDualRho_pullRhoInv d)).relabelOutgoing _ _
    (forgetArrow.pull_invDualRho_pullRhoInv a)

theorem ClosedUnderGluing.ketBordism_comp (h : regionData.ClosedUnderGluing forgetArrow) {unionData :
    Union boundaryFunctor}
    (hw : regionData.Unions unionData) (he : TwistExtends boundaryFunctor hermitianData)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) (g : BordismIsoClass boundaryFunctor hermitianData
      X Y) (x : BordismIsoClass boundaryFunctor hermitianData B X) :
    h.compose (unionData.tensor hermitianData g (adjointBordism (bar hermitianData hermitianLaws
      regionConjugation f))) (ketBordism hermitianData B X x) =
      ketBordism hermitianData A Y (h.compose (h.compose g x) f) := by
  obtain ⟨M,a₀,b₀,hf⟩ := regionData.exists_bordismRepresentative forgetArrow f
  obtain ⟨N,b₁,c₀,hx⟩ := regionData.exists_bordismRepresentative forgetArrow x
  obtain ⟨Q,c₁,d₀,hg⟩ := regionData.exists_bordismRepresentative forgetArrow g
  obtain ⟨p,hp⟩ := (h.isComposite g x).on_boundaryMaps hx hg
  obtain ⟨r,hr⟩ := (h.isComposite (h.compose g x) f).on_boundaryMaps hf hp
  obtain ⟨w,hw'⟩ := hw.tensor hg (hf.transposed (regionConjugation := regionConjugation) (hermitianLaws :=
    hermitianLaws) he)
  have h₁ := (h.isComposite _ _).on_cone hx.ket hw' (BoundaryPushout.fork forgetArrow p r w)
  have h₂ := hr.ket
  rw [post_nil, post_join, ← post_comp d₀, ← post_comp (forgetArrow.pullRhoInv _ _ _),
    BoundaryPushout.fork_leftMap, BoundaryPushout.fork_rightMap] at h₁
  rw [← post_comp d₀, ← forgetArrow.post_pullRhoInv a₀] at h₂
  exact h₁.eq h₂

end Realization

end Wormholes.Spatial.Germ.Outward
