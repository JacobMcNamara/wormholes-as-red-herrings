module

public import Wormholes.BUMaximal
public import Wormholes.BUOrthogonal
public import Wormholes.BUHilbert

/-!
# Decomposition into μ-sectors (7.54)–(7.55)

Choose a maximal orthogonal family of isometries iₐ ∶ μₐ → X.
The projectors iₐ iₐ† sum to id_X because a nonzero complementary
projector would admit another sector. Here a ranges over copies
of sectors. Grouping isomorphic copies gives the sum over μ in (7.55).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

/-- An orthogonal decomposition of X into simple objects, recording
both the sum on vectors and the sum in the weak* topology. -/
structure SectorResolution (X : CBU.{w} bordisms partitionFunction traceFolds) where
  occurrences : Set (SectorIn X)
  orthogonal : occurrences.Pairwise SectorIn.orthogonal
  strong : ∀ A x, HasSum (fun i : occurrences => i.val.range.val.val A x) (X.projector.val A x)
  normal : HasSum (fun i : occurrences => weak i.val.range) (weak (𝟙 X))

/-- Atomicity follows from the geometric minimal-projection theorem and
the strong sum construction. No QFT realization or decomposition of X
is a hypothesis. -/
theorem atomic (cylinders : bordisms.CylinderSemigroup) (X : CBU.{w} bordisms partitionFunction traceFolds) :
    Nonempty (SectorResolution X) := by
  obtain ⟨s,ho,hm⟩ := SectorIn.maximal cylinders X
  obtain ⟨q,_,hs,hb,ht,hw⟩ := orthogonal_sum (fun i : s => i.val.range)
    (fun i => i.val.idempotent) (fun i => i.val.self)
    (fun i j hij => (ho i.property j.property (fun h => hij (Subtype.ext h))).range_comp)
  have he : q = 𝟙 X := SectorIn.total cylinders hm q hs (fun v hv => hb ⟨v,hv⟩)
  subst q
  exact ⟨⟨s, ho, ht, hw⟩⟩

namespace SectorResolution

variable (d : SectorResolution X)

theorem sector (cylinders : bordisms.CylinderSemigroup) (i : d.occurrences) :
    IsSector (ofProjector.{w} i.val.obj) := sector_of_minimal cylinders _ i.val.minimal

/-- On the actual Hilbert space of the image, the sum acts as the identity. -/
theorem hasSum (A : Obj) (x : X.overlapSpace A) :
    HasSum (fun i : d.occurrences => act i.val.range A x) x :=
  hasSum_act_of_ambient (fun i : d.occurrences => i.val.range) A x (d.strong A x)

/-- Arrows are determined by restriction to the sector occurrences. -/
theorem hom_ext {f g : X ⟶ Y} (h : ∀ i : d.occurrences, i.val.inclusion ≫ f = i.val.inclusion ≫ g) :
    f = g := by
  apply CBU.hom_ext
  apply BUSum.arrow_ext
  intro A x
  have he (u : X ⟶ Y) :
      HasSum (fun i : d.occurrences => (i.val.range ≫ u).val.val A x) (u.val.val A x) := by
    have hs := (u.val.val A).hasSum (d.strong A x)
    have hx : u.val.val A (X.projector.val A x) = u.val.val A x :=
      congrArg (fun v : X.ambient ⟶ Y.ambient => v.val A x) u.property.1
    rw [hx] at hs
    exact hs
  have hh (i : d.occurrences) : i.val.range ≫ f = i.val.range ≫ g := by
    rw [SectorIn.range, Category.assoc, Category.assoc, h i]
  have hf := he f
  simp_rw [hh] at hf
  exact hf.unique (he g)

end SectorResolution
end Wormholes.TracePairingData.CBU
