module

public import Wormholes.GluingTracePairing
public import Wormholes.GluingNaturality
public import Wormholes.GluingInterchange
public import Wormholes.SourcePinPlusIdentities
public import Wormholes.SpatialOutwardBordismOps

/-!
# Unitary bordism categories (§§3.1–3.2.1)

C is the groupoid of connected spatial manifolds with Hermitian
structure and unitary isomorphisms. The functor R takes each region
to its boundary. By partial duality (3.10), a representative of
N : A ⟶ B has an identification B ⊔ A^∨ ≅ ∂N. For 𝓧-manifolds
this identification includes the germs of spacetime.

`GluingAction` specifies which components are identified, the
isomorphisms used to identify them and the boundary left over.
One can also identify two components of the same bordism.
`twist_invariant` expresses naturality of θ on all bordisms
in this description, (3.23)–(3.24).

SourceUnitary constructs these operations for 𝓧-manifolds.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}

local notation "emptyBoundary" => Boundary.empty Component
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

/-- The geometric laws used by the categorical proof. Theorem 1.1
constructs this structure from 𝓧 and the choices in §3.2. -/
structure UnitaryBordism (boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component) (hermitianData :
    Boundary.HermitianData Component) where
  /-- Conjugation commutes with reversal of the arrow of time. -/
  commute : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime = hermitianData.reverseArrowOfTime ⋙
    hermitianData.bar
  /-- Conjugating ρ_A gives ρ_{Ā} ∘ θ_{Ā}, as in (A.6). -/
  hermitian : hermitianData.ConjugatesRho commute
  /-- Disjoint union of regions with ∂(M ⊔ N) ≅ ∂M ⊔ ∂N. -/
  union : Union boundaryFunctor
  /-- Gluing on bordisms, compatible with disjoint union. -/
  gluing : GluingAction hermitianData union
  /-- Conjugation of regions, compatible with conjugation of their boundaries. -/
  regionConjugation : RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar)
  /-- Conjugation preserves disjoint union up to isomorphism of regions. -/
  monoidal : ConjugationDisjointUnion hermitianData.bar regionConjugation union
  /-- Applying θ to the entire outgoing boundary fixes each bordism. -/
  twist_invariant : ∀ {A : Boundary.{w} Component} (x : OutgoingIsoClass boundaryFunctor A),
    relabelBoundary (Boundary.twist hermitianData.twistIso A) x = x
  /-- Conjugation preserves composition of bordisms. -/
  covariant : let L := (hermitianData.hermitianLaws_iff_conjugatesRho commute).mpr hermitian
    ∀ {A B X} (g : BordismIsoClass boundaryFunctor hermitianData B X) (f : BordismIsoClass boundaryFunctor
      hermitianData A B),
      bar hermitianData L regionConjugation (gluing.compose g f) = gluing.compose (bar hermitianData L
        regionConjugation g) (bar hermitianData L regionConjugation f)

namespace UnitaryBordism

variable (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData)

include unitaryBordisms in
theorem hermitianLaws : hermitianData.HermitianLaws :=
  (hermitianData.hermitianLaws_iff_conjugatesRho unitaryBordisms.commute).mpr unitaryBordisms.hermitian

include unitaryBordisms in
theorem extendsTwist : TwistExtends boundaryFunctor hermitianData :=
    (relabelBoundary_twist_iff hermitianData).mp unitaryBordisms.twist_invariant

/-- Closed bordisms, with disjoint union and conjugation. -/
def Closed (_U : UnitaryBordism boundaryFunctor hermitianData) := BordismIsoClass boundaryFunctor hermitianData
    (emptyBoundary) (emptyBoundary)

instance : CommMonoid unitaryBordisms.Closed := unitaryBordisms.gluing.closedMonoid
instance : Star unitaryBordisms.Closed := ⟨dagger hermitianData unitaryBordisms.hermitianLaws
    unitaryBordisms.regionConjugation⟩

/-- A closed class as the corresponding endomorphism of the empty boundary. -/
def asArrow : unitaryBordisms.Closed ≃ BordismIsoClass boundaryFunctor hermitianData (emptyBoundary)
    (emptyBoundary) := Equiv.refl _

/-- Composition, super-trace and their identities, including (3.32). -/
def bordismGluing : BordismGluing hermitianData unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation
    unitaryBordisms.union unitaryBordisms.Closed where
  twistExtension := unitaryBordisms.extendsTwist
  conjugationDisjointUnion := unitaryBordisms.monoidal
  compose := unitaryBordisms.gluing.compose
  assoc := unitaryBordisms.gluing.compose_assoc
  outgoing := unitaryBordisms.gluing.compose_relabelOutgoing
  comp_relabel := unitaryBordisms.gluing.comp_relabel
  reflection := unitaryBordisms.gluing.reflection unitaryBordisms.hermitianLaws
    unitaryBordisms.regionConjugation unitaryBordisms.extendsTwist unitaryBordisms.covariant
  conjugate := unitaryBordisms.covariant
  interchange := unitaryBordisms.gluing.interchange
  closed := unitaryBordisms.asArrow.symm
  closed_compose _ _ := rfl
  closed_dag _ := rfl
  empty_compose := unitaryBordisms.gluing.empty_compose
  str f := unitaryBordisms.asArrow.symm (unitaryBordisms.gluing.supertrace f)
  str_empty := unitaryBordisms.gluing.supertrace_empty
  str_pair := unitaryBordisms.gluing.supertrace_pair
  cyclic := unitaryBordisms.gluing.cyclic
  cross := unitaryBordisms.gluing.cross
  ketBordism_pairing := unitaryBordisms.gluing.gram unitaryBordisms.hermitianLaws
    unitaryBordisms.regionConjugation
  ketBordism_comp := unitaryBordisms.gluing.ketBordism_comp unitaryBordisms.hermitianLaws
    unitaryBordisms.regionConjugation unitaryBordisms.extendsTwist

/-- The bordism operations before choosing time translations. -/
abbrev bordisms : Bordisms unitaryBordisms.Closed (Boundary.{w} Component) :=
    unitaryBordisms.bordismGluing.bordisms

theorem ketBordism_pairing (f g : BordismIsoClass boundaryFunctor hermitianData A B) :
    unitaryBordisms.bordisms.closed (unitaryBordisms.bordisms.comp (unitaryBordisms.bordisms.dag
      (ketBordism hermitianData A B f)) (ketBordism hermitianData A B g)) =
      unitaryBordisms.bordisms.bordismTrace (unitaryBordisms.bordisms.comp (unitaryBordisms.bordisms.dag f) g) :=
  unitaryBordisms.bordisms.ketBordism_pairing f g

/-- Each bordism admits a cut parallel to its outgoing boundary at some
positive time. Conjugation preserves the cylinder parameter. -/
structure Cylinders extends unitaryBordisms.bordisms.Cylinders where
  stable : unitaryBordisms.bordismGluing.Stable toCylinders

/-- The cut used in Appendix B can be checked on preparations alone.
Apply the cut to |N⟩_Bord, then use the inverse of (3.31). This
cuts off cylinders with the same parameter at both ends of N. -/
theorem cut_iff_preparations
    (c : ∀ A (t : ℝ), 0 < t → BordismIsoClass boundaryFunctor hermitianData A A)
    (reflect : ∀ A t ht, dagger hermitianData unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation
      (c A t ht) = c A t ht)
    (union : ∀ A B t ht, c (A.sum B) t ht = unitaryBordisms.union.tensor hermitianData (c A t ht) (c B t ht))
    (stable : ∀ A t ht, bar hermitianData unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation
      (c A t ht) = c (conjugateBoundary A) t ht) :
    (∀ {A B} (f : BordismIsoClass boundaryFunctor hermitianData A B), ∃ (t : ℝ) (ht : 0 < t),
      ∃ g : BordismIsoClass boundaryFunctor hermitianData A B, unitaryBordisms.gluing.compose (c B t ht) g = f) ↔
    (∀ B (x : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) B), ∃ (t : ℝ) (ht : 0 < t),
      ∃ y : BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) B, unitaryBordisms.gluing.compose
        (c B t ht) y = x) := by
  constructor
  · exact fun cut _ x => cut x
  · intro cut A B f
    obtain ⟨t, ht, y, hy⟩ := cut _ (ketBordism hermitianData A B f)
    obtain ⟨g, rfl⟩ := (ketBordism hermitianData A B).surjective y
    refine ⟨t, ht, unitaryBordisms.gluing.compose g (c A t ht), (ketBordism hermitianData A B).injective ?_⟩
    rw [← unitaryBordisms.gluing.compose_assoc,
      ← unitaryBordisms.gluing.ketBordism_comp unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation
        unitaryBordisms.extendsTwist, stable, reflect, ← union]
    exact hy

/-! ## Closed bordisms

The empty boundary has a unique identification with ∅. In these coordinates
multiplication and star agree with disjoint union and conjugation,
although composition uses a different chart.
-/

open ComponentMaps GluingDiagram

/-- Regard a closed manifold as a bordism ∅ ⟶ ∅. -/
def scalar : OutgoingIsoClass boundaryFunctor (emptyBoundary) ≃ unitaryBordisms.Closed :=
  (prepare hermitianData emptyBoundary).trans unitaryBordisms.asArrow.symm

theorem scalar_empty : unitaryBordisms.scalar unitaryBordisms.gluing.empty = 1 := rfl

theorem scalar_conj (x : OutgoingIsoClass boundaryFunctor (emptyBoundary)) :
    star (unitaryBordisms.scalar x) =
      unitaryBordisms.scalar (relabelBoundary (eqToHom (Boundary.map_empty hermitianData.bar))
        (unitaryBordisms.regionConjugation.conj x)) := by
  change dagger hermitianData unitaryBordisms.hermitianLaws unitaryBordisms.regionConjugation
    (prepare hermitianData (emptyBoundary) x) =
    prepare hermitianData (emptyBoundary) (relabelBoundary _ (unitaryBordisms.regionConjugation.conj x))
  rw [dagger_eq, prepare, unitaryBordisms.regionConjugation.conj_relabelBoundary, relabelBoundary_comp,
    relabelBoundary_comp]
  apply congrArg (fun u => relabelBoundary u (unitaryBordisms.regionConjugation.conj x))
  apply Boundary.carry_injective
  ext1 i
  exact PEmpty.elim i.1

theorem scalar_union (x y : OutgoingIsoClass boundaryFunctor (emptyBoundary)) :
    unitaryBordisms.scalar x * unitaryBordisms.scalar y =
      unitaryBordisms.scalar (relabelBoundary (inv (show (emptyBoundary) ⟶
        (emptyBoundary).sum (emptyBoundary) from Boundary.unitL (emptyBoundary)))
        (unitaryBordisms.union.pair x y)) := by
  let S := unitaryBordisms.gluing
  let u := Boundary.appendEmpty (dual_empty hermitianData) (emptyBoundary)
  let v := inv (show (emptyBoundary) ⟶ (emptyBoundary).sum (emptyBoundary) from Boundary.unitL (emptyBoundary))
  let l := (S.swap x y).followedBy (((S.rename u y).pair (S.rename u x)).followedBy
    (S.attach (prepare hermitianData (emptyBoundary) x) (prepare hermitianData (emptyBoundary) y)))
  let r := (S.rename v (unitaryBordisms.union.pair x y)).followedBy (S.rename u _)
  apply l.eq r
  intro p a
  induction a using p.cases_pair with | h a₁ a₂ =>
  rw [p.empty_eq a₁, p.empty_eq a₂]
  let n := nil p.componentFunctor p.target
  have t := sends_reindex (p := p) _ (p.asOutgoing_empty emptyBoundary n)
  exact agree ((sends_swap n n).comp ((t.tensor t).comp (sends_composition p n n n n)))
    ((sends_reindex _ (p.pull_inv (pull_unitL _ _ n))).comp t) (by simp)

end UnitaryBordism
end Wormholes
