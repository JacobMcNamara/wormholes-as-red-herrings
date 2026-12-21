module

public import Wormholes.DecompositionOfResolution
public import Wormholes.SectorResolution

/-!
# Weighted traces in a finite sector resolution

The regular Hilbert inner product computes the diagonal matrix trace,
weighted by the intrinsic dimensions of the representative sectors.
Completed right multiplication removes the off-diagonal contributions;
the Schur coefficient then evaluates each minimal corner.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.SectorRepresentatives.Resolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {traceFolds : bordisms.TraceFolds} {partitionFunction : PartitionFunction reflection}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {Y : ProjectorImage bordisms partitionFunction traceFolds}
  (resolution : sectors.Resolution Y) (cylinders : bordisms.CylinderSemigroup)

/-- Compressing an arrow to one occurrence multiplies that occurrence's
projection by its diagonal matrix coefficient. -/
theorem compression_matrix (f : Y ⟶ Y) (p : resolution.pieces) (X : Obj)
    (x : bordisms.HSHom partitionFunction X Y.obj) :
    p.val X (f.val X (p.val X x)) =
      (resolution.decomposition.matrix cylinders resolution.decomposition f p p) • p.val X x := by
  let c := resolution.decomposition.matrix cylinders resolution.decomposition f p p
  have hs : resolution.incl p ≫ f ≫ resolution.retr p = c • 𝟙 (sectors.rep (resolution.label p)) :=
    sectors.scalar_same cylinders (resolution.incl p ≫ f ≫ resolution.retr p)
  have hc : (resolution.retr p ≫ resolution.incl p) ≫ f ≫ (resolution.retr p ≫ resolution.incl p) =
      c • (resolution.retr p ≫ resolution.incl p) := by
    calc
      _ = resolution.retr p ≫ (resolution.incl p ≫ f ≫ resolution.retr p) ≫ resolution.incl p := by
        simp only [Category.assoc]
      _ = resolution.retr p ≫ (c • 𝟙 (sectors.rep (resolution.label p))) ≫ resolution.incl p := by rw [hs]
      _ = _ := by
        simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
  have he := congrArg (fun g : Y ⟶ Y => g.val X x) hc
  change (resolution.retr p ≫ resolution.incl p).val X (f.val X ((resolution.retr p ≫
    resolution.incl p).val X x)) =
    c • (resolution.retr p ≫ resolution.incl p).val X x at he
  simpa only [resolution.retr_incl_val] using he

/-- The norm of a piece's regular representative is its intrinsic weight. -/
theorem weight_eq_piece_norm (p : resolution.pieces) (a : bordisms.HSHom partitionFunction Y.obj Y.obj)
    (ha : regularL partitionFunction traceFolds a = Y.projector) :
    sectors.sectorDimension cylinders (resolution.label p) = ‖p.val Y.obj a‖ ^ 2 := by
  let V : ProjectorImage bordisms partitionFunction traceFolds := ⟨Y.obj, p.val,
    (resolution.minimal _ p.property).1.1⟩
  have hV : V.IsMinimal := (resolution.minimal _ p.property).1
  have hb := projector_subvector partitionFunction traceFolds hV.1 (resolution.minimal _ p.property).2
    Y.isProjector ha
  exact (ProjectorImage.dimension_iso cylinders (sectors.minimal _) hV (resolution.iso p)
    (resolution.dagger p)).trans
    (V.dimension_eq cylinders hV _ hb)

/-- A diagonal contribution can be evaluated within its minimal corner. -/
theorem inner_piece_matrix (f : Y ⟶ Y) (p : resolution.pieces)
    (a : bordisms.HSHom partitionFunction Y.obj Y.obj) (ha : regularL partitionFunction traceFolds a =
      Y.projector) :
    inner ℂ (p.val Y.obj a) (f.val Y.obj a) =
      (resolution.decomposition.matrix cylinders resolution.decomposition f p p) * (sectors.sectorDimension
        cylinders (resolution.label p) : ℂ) := by
  let b := p.val Y.obj a
  have hp := (resolution.minimal _ p.property).1.1
  have hb : regularL partitionFunction traceFolds b = p.val :=
    projector_subvector partitionFunction traceFolds hp (resolution.minimal _ p.property).2 Y.isProjector ha
  have hfix : p.val Y.obj b = b := hp.idem Y.obj a
  have hbdag : bordisms.dagger partitionFunction b = b := by
    apply regularL_injective partitionFunction traceFolds cylinders
    funext X
    change compose partitionFunction traceFolds X Y.obj Y.obj (bordisms.dagger partitionFunction b) =
      compose partitionFunction traceFolds X Y.obj Y.obj b
    rw [← compose_adjoint]
    change (regularL partitionFunction traceFolds b X).adjoint = regularL partitionFunction traceFolds b X
    rw [hb]
    exact hp.self X
  let r := (compose partitionFunction traceFolds Y.obj Y.obj Y.obj).flip b
  have hr : r.adjoint = r := by
    dsimp only [r]
    rw [flip_compose_adjoint, hbdag]
  have hra : r a = b := by
    change regularL partitionFunction traceFolds a Y.obj b = b
    rw [ha]
    exact (resolution.minimal _ p.property).2 Y.obj a
  have hrb : r b = b := by
    change regularL partitionFunction traceFolds b Y.obj b = b
    rw [hb]
    exact hfix
  have hrf : r (f.val Y.obj a) = f.val Y.obj b := by
    have h := multiplier_compose partitionFunction traceFolds f.property.1 a b
    change f.val Y.obj (r a) = r (f.val Y.obj a) at h
    rw [hra] at h
    exact h.symm
  have hright : inner ℂ b (f.val Y.obj a) = inner ℂ b (f.val Y.obj b) := by
    calc
      _ = inner ℂ (r b) (f.val Y.obj a) := by rw [hrb]
      _ = inner ℂ b (r.adjoint (f.val Y.obj a)) :=
        (ContinuousLinearMap.adjoint_inner_right r b _).symm
      _ = _ := by rw [hr, hrf]
  have hleft : inner ℂ b (f.val Y.obj b) =
      inner ℂ b (p.val Y.obj (f.val Y.obj b)) := by
    calc
      _ = inner ℂ (p.val Y.obj b) (f.val Y.obj b) := by rw [hfix]
      _ = inner ℂ b ((p.val Y.obj).adjoint (f.val Y.obj b)) :=
        (ContinuousLinearMap.adjoint_inner_right (p.val Y.obj) b _).symm
      _ = _ := by rw [hp.self]
  change inner ℂ b (f.val Y.obj a) = _
  rw [hright, hleft, resolution.compression_matrix cylinders f p Y.obj a,
    inner_smul_right, inner_self_eq_norm_sq_to_K, resolution.weight_eq_piece_norm cylinders p a ha]
  push_cast
  rfl

/-- The regular Hilbert trace is the matrix trace weighted by sector dimensions. -/
theorem trace_matrix (f : Y ⟶ Y) (a : bordisms.HSHom partitionFunction Y.obj Y.obj)
    (ha : regularL partitionFunction traceFolds a = Y.projector) :
    inner ℂ a (f.val Y.obj a) =
      ∑ leftFamily : resolution.pieces, (resolution.decomposition.matrix cylinders resolution.decomposition
        f leftFamily leftFamily) *
        (sectors.sectorDimension cylinders (resolution.label leftFamily) : ℂ) := by
  have hfix : Y.projector Y.obj a = a :=
    regularL_injective partitionFunction traceFolds cylinders
      ((projector_subvector partitionFunction traceFolds Y.isProjector Y.isProjector.under_self
        Y.isProjector ha).trans ha.symm)
  have hsum : ∑ leftFamily : resolution.pieces, leftFamily.val Y.obj a = a := by
    calc
      _ = (∑ leftFamily : resolution.pieces, leftFamily.val) Y.obj a := by
        simp only [Finset.sum_apply, sum_apply]
      _ = (∑ leftFamily ∈ resolution.pieces, leftFamily) Y.obj a := by
        rw [Finset.sum_coe_sort resolution.pieces (fun leftFamily : bordisms.LeftFamily partitionFunction
          Y.obj Y.obj => leftFamily)]
      _ = a := by rw [resolution.total, hfix]
  calc
    _ = inner ℂ (∑ leftFamily : resolution.pieces, leftFamily.val Y.obj a) (f.val Y.obj a) := by rw [hsum]
    _ = ∑ leftFamily : resolution.pieces, inner ℂ (leftFamily.val Y.obj a) (f.val Y.obj a) := by rw [sum_inner]
    _ = _ := Finset.sum_congr rfl fun leftFamily _ => resolution.inner_piece_matrix cylinders f leftFamily a ha

end Wormholes.TracePairingData.SectorRepresentatives.Resolution
