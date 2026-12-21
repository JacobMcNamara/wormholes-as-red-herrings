module

public import Wormholes.SectorResolution

/-!
# Inclusion and retraction arrows for finite sector resolutions

The chosen isomorphism of each simple representative with a subprojection
gives an isometric inclusion into the resolved object. Its dagger is a
retraction. Distinct occurrences are orthogonal, including occurrences
carrying the same representative label, and their projections sum to identity.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.SectorRepresentatives.Resolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {traceFolds : bordisms.TraceFolds} {partitionFunction : PartitionFunction reflection}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {Y : ProjectorImage bordisms partitionFunction traceFolds} (resolution : sectors.Resolution Y)

/-- Include a chosen simple representative into the resolved object. -/
def incl (p : resolution.pieces) : sectors.rep (resolution.label p) ⟶ Y := by
  refine ⟨(resolution.iso p).hom.val, ?_⟩
  refine ⟨(resolution.iso p).hom.property.1, ?_, (resolution.iso p).hom.property.2.2⟩
  intro X x
  have hx : p.val X ((resolution.iso p).hom.val X x) = (resolution.iso p).hom.val X x :=
    (resolution.iso p).hom.property.2.1 X x
  exact (congrArg (Y.projector X) hx).symm.trans
    (((resolution.minimal _ p.property).2 X _).trans hx)

/-- Retract to a chosen simple representative by the dagger inclusion. -/
def retr (p : resolution.pieces) : Y ⟶ sectors.rep (resolution.label p) :=
  imageDagger partitionFunction traceFolds (resolution.incl p)

@[simp]
theorem incl_val (p : resolution.pieces) : (resolution.incl p).val = (resolution.iso p).hom.val := rfl

theorem retr_eq_dagger (p : resolution.pieces) : resolution.retr p = imageDagger partitionFunction traceFolds
    (resolution.incl p) := rfl

@[simp]
theorem retr_val (p : resolution.pieces) : (resolution.retr p).val = (resolution.iso p).inv.val := by
  rw [resolution.dagger p]
  rfl

/-- Each inclusion is an isometry onto its summand. -/
@[simp]
theorem incl_retr (p : resolution.pieces) : resolution.incl p ≫ resolution.retr p = 𝟙 (sectors.rep
    (resolution.label p)) := by
  apply Subtype.ext
  funext X
  ext x
  change (resolution.retr p).val X ((resolution.incl p).val X x) =
    (sectors.rep (resolution.label p)).projector X x
  rw [resolution.retr_val, resolution.incl_val]
  exact congrArg (fun f : sectors.rep (resolution.label p) ⟶ sectors.rep (resolution.label p) => f.val X x)
    (resolution.iso p).hom_inv_id

/-- The projection onto an occurrence is its original subprojection family. -/
theorem retr_incl_val (p : resolution.pieces) : (resolution.retr p ≫ resolution.incl p).val = p.val := by
  funext X
  ext x
  change (resolution.incl p).val X ((resolution.retr p).val X x) = p.val X x
  rw [resolution.retr_val, resolution.incl_val]
  exact congrArg (fun f => f.val X x) (resolution.iso p).inv_hom_id

/-- Different occurrences are orthogonal, regardless of their labels. -/
theorem incl_retr_zero (p q : resolution.pieces) (hpq : p ≠ q) : resolution.incl p ≫ resolution.retr q = 0 := by
  have horth : Orthogonal q.val p.val :=
    resolution.orthogonal q.property p.property (fun h => hpq (Subtype.ext h.symm))
  apply Subtype.ext
  funext X
  ext x
  change (resolution.retr q).val X ((resolution.incl p).val X x) = 0
  rw [resolution.retr_val, resolution.incl_val]
  calc
    (resolution.iso q).inv.val X ((resolution.iso p).hom.val X x) =
        (resolution.iso q).inv.val X (q.val X ((resolution.iso p).hom.val X x)) :=
      ((resolution.iso q).inv.property.2.2 X _).symm
    _ = (resolution.iso q).inv.val X (q.val X (p.val X ((resolution.iso p).hom.val X x))) := by
      rw [(resolution.iso p).hom.property.2.1 X x]
    _ = 0 := by rw [horth X, map_zero]

/-- The finite family of summand projections resolves the identity. -/
theorem total_id : ∑ leftFamily : resolution.pieces, resolution.retr leftFamily ≫ resolution.incl leftFamily =
    𝟙 Y := by
  apply Subtype.ext
  change (supportedSubmodule partitionFunction traceFolds Y Y).subtype
    (∑ leftFamily : resolution.pieces, resolution.retr leftFamily ≫ resolution.incl leftFamily) = Y.projector
  rw [map_sum]
  change ∑ leftFamily : resolution.pieces, (resolution.retr leftFamily ≫ resolution.incl leftFamily).val =
    Y.projector
  simp only [resolution.retr_incl_val]
  exact (Finset.sum_coe_sort resolution.pieces (fun leftFamily : bordisms.LeftFamily partitionFunction Y.obj
    Y.obj => leftFamily)).trans resolution.total

end Wormholes.TracePairingData.SectorRepresentatives.Resolution
