module

public import Wormholes.SpatialOutwardConjugateDagger
public import Wormholes.SpatialOutwardBarTensor
public import Wormholes.SpatialKetDisjointUnion

/-!
# Composition and super-trace by gluing (§§3.1 and 3.2.2)

All components of A ⟶ B can be treated as outgoing by writing
the boundary as B ⊔ A^∨. We glue opposite arrows of time along
the common boundary. Identifying the two ends of an endomorphism
gives the super-trace `str`. The ordinary trace `ordinaryTrace`
inserts θ. We derive its cyclicity and multiplicativity.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_trans pair_id pair_comp swap_trans swap_square
  appendEmpty appendEmpty_natural map_empty map_sum map_involutive_obj)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (hermitianData : Boundary.HermitianData Component)
  {A B U V X Y : Boundary.{w} Component}


variable (hermitianLaws : hermitianData.HermitianLaws) (regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar))

universe c
variable (unionData : Union boundaryFunctor) (Closed : Type c) [Star Closed] [CommMonoid Closed]
local notation "emptyBoundary" => Boundary.empty Component
local notation "θ" => Boundary.twist hermitianData.twistIso
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation
local notation "t" => Union.tensor unionData hermitianData

structure BordismGluing where
  twistExtension : TwistExtends boundaryFunctor hermitianData
  conjugationDisjointUnion : ConjugationDisjointUnion hermitianData.bar regionConjugation unionData
  /-- Composition g ∘ f by gluing along the common boundary B. -/
  compose : ∀ {A B X : Boundary.{w} Component}, BordismIsoClass boundaryFunctor hermitianData B X →
    BordismIsoClass boundaryFunctor hermitianData A B → BordismIsoClass boundaryFunctor hermitianData A X
  assoc : ∀ {A B U V} (f : BordismIsoClass boundaryFunctor hermitianData U V)
    (g : BordismIsoClass boundaryFunctor hermitianData B U) (x : BordismIsoClass boundaryFunctor hermitianData
    A B),
    compose (compose f g) x = compose f (compose g x)
  outgoing : ∀ {A B U V} (u : U ⟶ V) (f : BordismIsoClass boundaryFunctor hermitianData B U)
    (g : BordismIsoClass boundaryFunctor hermitianData A B),
    compose (relabelOutgoing hermitianData u f) g = relabelOutgoing hermitianData u (compose f g)
  /-- Changing both identifications of the common boundary by u
  leaves the composite 𝓧-bordism unchanged. -/
  comp_relabel : ∀ {A B U V} (u : B ⟶ U) (f : BordismIsoClass boundaryFunctor hermitianData B V)
    (g : BordismIsoClass boundaryFunctor hermitianData A B),
    compose (relabelIncoming hermitianData u f) (relabelOutgoing hermitianData u g) = compose f g
  reflection : ∀ {A B U} (g : BordismIsoClass boundaryFunctor hermitianData B U)
    (f : BordismIsoClass boundaryFunctor hermitianData A B),
    adjointBordism (compose g f) = compose (adjointBordism f) (adjointBordism g)
  conjugate : ∀ {A B U} (g : BordismIsoClass boundaryFunctor hermitianData B U)
    (f : BordismIsoClass boundaryFunctor hermitianData A B),
    bar hermitianData hermitianLaws regionConjugation (compose g f) = compose (bar hermitianData hermitianLaws
      regionConjugation g) (bar hermitianData hermitianLaws regionConjugation f)
  interchange : ∀ {A B X U V Y} (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B)
      (j : BordismIsoClass boundaryFunctor hermitianData V Y) (i : BordismIsoClass boundaryFunctor
        hermitianData U V),
    t (compose g f) (compose j i) = compose (t g j) (t f i)
  closed : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (emptyBoundary) ≃ Closed
  closed_compose : ∀ f g, closed (compose f g) = closed f * closed g
  closed_dag : ∀ f, closed (adjointBordism f) = star (closed f)
  empty_compose : ∀ {A} (f : BordismIsoClass boundaryFunctor hermitianData A (emptyBoundary)),
    compose (closed.symm 1) f = f
  /-- The super-trace (3.27) glues the two copies of A directly. -/
  str : ∀ {A : Boundary.{w} Component}, BordismIsoClass boundaryFunctor hermitianData A A → Closed
  str_empty : ∀ f : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) (emptyBoundary), str f =
    closed f
  str_pair : ∀ {A B} (f : BordismIsoClass boundaryFunctor hermitianData A A)
    (g : BordismIsoClass boundaryFunctor hermitianData B B), str (t f g) = str f * str g
  cyclic : ∀ {A B} (f : BordismIsoClass boundaryFunctor hermitianData A B)
    (g : BordismIsoClass boundaryFunctor hermitianData B A), str (compose g f) = str (compose f g)
  cross : ∀ {A} (f g : BordismIsoClass boundaryFunctor hermitianData A A),
    str (relabelIncoming hermitianData (Boundary.swap A A) (t f g)) = str (compose f g)
  /-- The overlap of ket bordisms equals the trace pairing (3.32). -/
  ketBordism_pairing : ∀ {A B} (f g : BordismIsoClass boundaryFunctor hermitianData A B),
    closed (compose (adjointBordism (ketBordism hermitianData A B f)) (ketBordism hermitianData A B g)) =
      str (relabelOutgoing hermitianData (θ A) (compose (adjointBordism f) g))
  /-- The ket of g ∘ x ∘ f is (g ⊔ (f̄)†) ∘ |x⟩_Bord. -/
  ketBordism_comp : ∀ {A B X Y} (f : BordismIsoClass boundaryFunctor hermitianData A B)
    (g : BordismIsoClass boundaryFunctor hermitianData X Y) (x : BordismIsoClass boundaryFunctor hermitianData
    B X),
    compose (t g (adjointBordism (bar hermitianData hermitianLaws regionConjugation f)))
      (ketBordism hermitianData B X x) = ketBordism hermitianData A Y (compose (compose g x) f)

variable {hermitianData hermitianLaws regionConjugation unionData Closed} (gluing :
  BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)

/-- The trace tr_Bord(N) = str_Bord(θ_A ∘ N) of (3.28). -/
def BordismGluing.ordinaryTrace {A : Boundary.{w} Component} (f : BordismIsoClass boundaryFunctor hermitianData
    A A) : Closed :=
  gluing.str (relabelOutgoing hermitianData (θ A) f)

theorem BordismGluing.ordinaryTrace_empty (f : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary)
    (emptyBoundary)) :
    gluing.ordinaryTrace f = gluing.closed f := by
  rw [ordinaryTrace, Boundary.twist_empty]
  exact (congrArg gluing.str (outgoing_id hermitianData f)).trans (gluing.str_empty f)

theorem BordismGluing.ordinaryTrace_pair (f : BordismIsoClass boundaryFunctor hermitianData A A)
    (g : BordismIsoClass boundaryFunctor hermitianData B B) :
    gluing.ordinaryTrace (t f g) = gluing.ordinaryTrace f * gluing.ordinaryTrace g := by
  rw [ordinaryTrace, Boundary.twist_pair]
  erw [← unionData.tensor_outgoing, gluing.str_pair]
  rfl

theorem BordismGluing.ordinaryTrace_cyclic (f : BordismIsoClass boundaryFunctor hermitianData A B)
    (g : BordismIsoClass boundaryFunctor hermitianData B A) :
    gluing.ordinaryTrace (gluing.compose g f) = gluing.ordinaryTrace (gluing.compose f g) := by
  have ht : θ A ≫ θ A = 𝟙 A := (hermitianData.family_laws hermitianLaws).square A
  have h := gluing.comp_relabel (θ A) (relabelIncoming hermitianData (θ A) f) g
  rw [incoming_as_change, incoming_as_change, change_comp, ht, Category.id_comp, change_id,
    ← incoming_as_change, twist_move hermitianData hermitianLaws gluing.twistExtension] at h
  rw [ordinaryTrace, ← gluing.outgoing, gluing.cyclic, h, gluing.outgoing]
  rfl

end Wormholes.Spatial.Germ.Outward
