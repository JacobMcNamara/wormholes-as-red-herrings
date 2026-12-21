module

public import Wormholes.SourceZetaDescent

/-!
# Axioms for ζ on representatives and on closed bordisms

The axioms for ζ on (M,x) hold iff the values are induced by a
function on closed bordisms satisfying the same axioms. In particular,
passing to 𝓧-isomorphism classes loses no reflection positivity tests.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep GermRep.Bordism Outward

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {boundaryModel : Set ModelSpace}


namespace UnitaryStructure

variable [LocallyCompactSpace ModelSpace] {unitaryStructure : UnitaryStructure.{u,v,h,v',u',w} sources
  boundaryModel}
  {structureTopology : sources.XStructureTopology} {ζ : ∀ m, sources.XStructureOnClosed m → ℂ}
local notation "bordismCategory" => unitaryStructure.category
local notation "reflection" => unitaryStructure.category.bordisms.reflection

theorem axioms_iff :
    letI := unitaryStructure.closedTopology structureTopology
    unitaryStructure.Axioms structureTopology ζ ↔ ∃ Z : (bordismCategory).Closed → ℂ,
      (bordismCategory).Axioms Z ∧
      ∀ n : sources.ClosedXManifold, Z (ofPresentation unitaryStructure.reverses n) = ζ n.1 n.2 := by
  let _ := structureTopology.classes
  let _ := unitaryStructure.closedTopology structureTopology
  refine ⟨fun h => ⟨h.zetaOnClasses,h.categorical,h.zetaOnClasses_apply⟩,?_⟩
  rintro ⟨Z,h,hZ⟩
  let W : sources.ClosedIsoClass →* ℂ := {
    toFun := Z ∘ unitaryStructure.closed.symm
    map_one' := by rw [Function.comp_apply,map_one,h.normalized]
    map_mul' := by intro a b; rw [Function.comp_apply,map_mul,h.multiplicative]; rfl }
  have val (c : (bordismCategory).Closed) : W (unitaryStructure.closed c) = Z c := by
    change Z (unitaryStructure.closed.symm (unitaryStructure.closed c)) = _
    rw [MulEquiv.symm_apply_apply]
  have original (m) (x : sources.XStructureOnClosed m) : W (sources.classOf m x) = ζ m x := by
    erw [← unitaryStructure.closed_presentation ⟨m,x⟩,val,hZ]
  have kin : Kinematic unitaryStructure.conjugation structureTopology ζ := by
    apply (kinematic_iff _ _ _).mpr
    refine ⟨W,⟨h.continuous.comp (unitaryStructure.closedHomeomorph
      structureTopology).symm.continuous,?_,original⟩,?_⟩
    · intro c
      obtain ⟨x,rfl⟩ := unitaryStructure.closed.surjective c
      rw [← unitaryStructure.closed_star,val,val,h.reality]
    · intro W' h'
      apply MonoidHom.ext
      intro c
      obtain ⟨m,rfl⟩ := sources.exists_presentation c
      exact (h'.2.2 _ _).trans (original _ _).symm
  refine ⟨kin,?_⟩
  intro B q n x m a hx c
  choose f hf using fun i => (x i).represents unitaryStructure.reverses
  have he (i j) : ζ (m i j) (a i j) = Z ((reflection).overlap (B := B) (f i) (f j)) := by
    rw [← original,(unitaryStructure.pairing q (hf i) (hf j) _).mp (hx i j),val]
  simp only [he]
  exact (Complex.nonneg_iff.mp (h.positive B n f c)).1

end UnitaryStructure
end Wormholes.Source.SmoothStack
