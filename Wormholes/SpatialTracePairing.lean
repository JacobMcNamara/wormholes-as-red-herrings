module

public import Wormholes.SpatialKetBraMaps
public import Wormholes.SpatialSupertraceComposition
public import Wormholes.SpatialSupertrace
public import Wormholes.SpatialGluing

/-!
# The trace pairing as an overlap (3.32)

Glue the bra of N₁ to the ket of N₂. The two Hermitian structures
on the common boundary give the twist in the ordinary trace of
N₁† ∘ N₂, even though the final gluing is expressed as a super-trace.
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
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation

theorem pullRhoInv_twist (hermitianLaws : hermitianData.HermitianLaws) (forgetArrow :
    ForgetArrowOfTime hermitianData componentFunctor) (x : ComponentMaps componentFunctor A M) :
    pull componentFunctor (θ (conjugateBoundary A)) (forgetArrow.pullRhoInv A M x) = forgetArrow.pullRhoInv A M
      (pull componentFunctor (θ A) x) := by
  apply (forgetArrow.pullRhoInv A M).symm.injective
  rw [Equiv.symm_apply_apply]
  change pull componentFunctor (hermitianData.rhoAt rfl A) (forgetArrow.incoming (pull componentFunctor _
    (forgetArrow.pullRhoInv A M x))) = _
  have ht : hermitianData.inverseDualIso (θ (conjugateBoundary A)) = θ (hermitianData.dual (conjugateBoundary
    A)) := (hermitianData.family_laws hermitianLaws).reverseArrowOfTime_twist _
  have hn : hermitianData.rhoAt rfl A ≫ θ (hermitianData.dual (conjugateBoundary A)) = θ A ≫
    hermitianData.rhoAt rfl A :=
    Boundary.twist_natural hermitianData.twistIso _
  rw [forgetArrow.incoming_natural, ht, ← pull_comp, hn, pull_comp, forgetArrow.pullRho_pullRhoInv]

theorem ClosedUnderSupertrace.ketBordism_pairing (τ : regionData.ClosedUnderSupertrace forgetArrow)
    (h : regionData.ClosedUnderGluing forgetArrow)
    (f g : BordismIsoClass boundaryFunctor hermitianData A B) :
    h.compose (adjointBordism (ketBordism hermitianData A B f)) (ketBordism hermitianData A B g) =
      τ.supertrace (relabelOutgoing hermitianData (θ A) (h.compose (adjointBordism f) g)) := by
  obtain ⟨M,a,y,hg⟩ := regionData.exists_bordismRepresentative forgetArrow g
  obtain ⟨N,u,d,hf⟩ := regionData.exists_bordismRepresentative forgetArrow (adjointBordism f)
  obtain ⟨p,hp⟩ := (h.isComposite _ _).on_boundaryMaps hg hf
  have hp' := hp.relabelOutgoing (θ A) (post componentFunctor (pull componentFunctor (θ A) d) p.rightMap) (by
    rw [post_pull, ← pull_comp, show θ A ≫ θ A = 𝟙 A from (hermitianData.family_laws hermitianLaws).square A,
      pull_id])
  obtain ⟨k,hk⟩ := (τ.isSupertrace _).on_boundaryMaps hp'
  let s : BoundaryPushout (join componentFunctor y (forgetArrow.pullRhoInv A M a))
      (join componentFunctor u (pull componentFunctor (θ (conjugateBoundary A))
        (forgetArrow.pullRhoInv A N d))) := (p.close k).replace (by
    intro T v w
    simp only [post_join, join_eq, pullRhoInv_twist hermitianLaws, forgetArrow.post_pullRhoInv,
      (forgetArrow.pullRhoInv A T).injective.eq_iff])
  have hh := (h.isComposite _ _).on_cone hg.ket hf.bra s
  rw [post_nil, post_nil] at hh
  exact hh.eq hk

end Realization

end Wormholes.Spatial.Germ.Outward
