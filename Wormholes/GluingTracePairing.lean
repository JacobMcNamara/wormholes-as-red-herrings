module

public import Wormholes.GluingKetBra
public import Wormholes.GluingSupertrace

/-!
# The overlap of ket bordisms and the trace pairing (3.32)

The boundary identifications in the bra and ket give one twist on A.
Direct gluing with this twist computes tr_Bord(N₁† ∘ N₂) by (3.28).
The identity holds on closed bordisms before applying ζ.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {unionData : Union boundaryFunctor}

variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}
local notation "θ" => Boundary.twist hermitianData.twistIso

namespace GluingAction

variable (gluing : GluingAction hermitianData unionData)
open GluingDiagram

theorem gram (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation :
    RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar))
    (f g : BordismIsoClass boundaryFunctor hermitianData A B) :
    gluing.compose (dagger hermitianData hermitianLaws regionConjugation (ketBordism hermitianData A B f))
      (ketBordism hermitianData A B g) =
      gluing.supertrace (relabelOutgoing hermitianData (θ A) (gluing.compose (dagger hermitianData
        hermitianLaws regionConjugation f) g)) := by
  let l := ((gluing.ket g).pair (gluing.bra hermitianLaws regionConjugation f)).followedBy (gluing.attach _ _)
  let r := (gluing.attach (dagger hermitianData hermitianLaws regionConjugation f) g).followedBy
    ((gluing.rename (paired (θ A) (𝟙 (hermitianData.dual A))) _).followedBy (gluing.supertraceGluing _))
  apply l.eq r
  intro p z
  induction z using p.cases_pair with | h z₀ z₁ =>
  induction z₀ using p.cases_asOutgoing with | h a b =>
  induction z₁ using p.cases_asOutgoing with | h c d =>
  have ht : pull p.componentFunctor (θ A) (pull p.componentFunctor (θ A) d) = d := by
    rw [← pull_comp, show θ A ≫ θ A = 𝟙 A from (hermitianData.family_laws hermitianLaws).square A, pull_id]
  exact agree
    (((gluing.sends_ket g p a b).tensor (gluing.sends_bra hermitianLaws regionConjugation f p c d)).comp
      (sends_composition p _ _ _ _))
    ((sends_composition p a b c d).comp ((sends_outgoing a ht).comp (sends_supertrace p _ _)))
    (by simp only [true_and, join_eq, Realization.pullRhoInv_twist hermitianLaws,
        (p.forgetArrowOfTime.pullRhoInv A p.target).injective.eq_iff]
        exact and_congr Iff.rfl eq_comm)


end GluingAction

end Wormholes.Spatial.Germ.Outward
