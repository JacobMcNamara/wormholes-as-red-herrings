module

public import WStar.HilbertMatrixTest
public import WStar.FullEmbedding
public import WStar.NormalRestriction
public import Wormholes.BUDoubleCoefficient

/-!
# Normality of original-label embeddings across sum universes

Changing the universe of formal sums does not change the predual
topology of the double commutant. The regular operators at all incoming
boundaries form a separating family of normal linear maps in every
universe, so they detect both comparison maps.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData.CBU

open scoped CBUvN

universe s w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (X Y : CBUvN bordisms partitionFunction traceFolds)

set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 45000

/-- The regular coordinate at V. -/
def vNEvaluation (V : Obj) : (X ⟶ Y) →ₗ[ℂ] (bordisms.HSHom partitionFunction V X.obj →L[ℂ] bordisms.HSHom
    partitionFunction V Y.obj) where
  toFun f := f.val V
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def singletonPoint (V : Obj) :
    (embedding.{w}.obj X ⟶ embedding.{w}.obj Y) →ₗ[ℂ]
      (bordisms.HSHom partitionFunction V X.obj →L[ℂ] bordisms.HSHom partitionFunction V Y.obj) :=
  (vNEvaluation X Y V).comp (WStar.preimageLinear embedding.{w} X Y)

theorem singletonPoint_normal (V : Obj) :
    (presentation.hom (embedding.{w}.obj X) (embedding.{w}.obj Y)).Normal
      (WStar.Hilbert.duality (HilbertCat.of ℂ (bordisms.HSHom partitionFunction V X.obj))
        (HilbertCat.of ℂ (bordisms.HSHom partitionFunction V Y.obj))) (singletonPoint.{w} X Y V) := by
  let m := singletonPoint.{w} X Y V
  have hb (f : embedding.{w}.obj X ⟶ embedding.{w}.obj Y) : ‖m f‖ ≤ ‖f‖ := by
    have e := embedding_norm.{w} (embedding.{w}.preimage (X := X) (Y := Y) f)
    rw [Functor.map_preimage] at e
    exact (vN_norm_apply_le partitionFunction traceFolds (embedding.{w}.preimage f) V).trans_eq e.symm
  refine WStar.Hilbert.normal_of_dense_family (presentation.hom _ _) m m.map_add m.map_smul
    hb id ?_ (continuous_preimage_coeff.{w} X Y V)
  simp only [Set.range_id, Submodule.span_univ]
  exact top_unique (Submodule.le_topologicalClosure _)

theorem singletonPoint_ext (f : embedding.{w}.obj X ⟶ embedding.{w}.obj Y)
    (h : ∀ V, singletonPoint.{w} X Y V f = 0) : f = 0 := by
  have e : embedding.{w}.preimage (X := X) (Y := Y) f = 0 := by
    apply Subtype.ext
    funext V
    exact h V
  simpa only [Functor.map_preimage, Functor.map_zero] using congrArg embedding.{w}.map e

/-- Change of sum universe on the fully faithful image. -/
theorem normal_reembed :
    (presentation.hom (embedding.{w}.obj X) (embedding.{w}.obj Y)).Normal
      (presentation.hom (embedding.{s}.obj X) (embedding.{s}.obj Y))
      (fun f => embedding.{s}.map (embedding.{w}.preimage (X := X) (Y := Y) f)) := by
  let m := (embedding.{s}.mapLinearMap ℂ).comp (WStar.preimageLinear embedding.{w} X Y)
  have hb (f : embedding.{w}.obj X ⟶ embedding.{w}.obj Y) : ‖m f‖ ≤ 1 * ‖f‖ := by
    change ‖embedding.{s}.map (embedding.{w}.preimage (X := X) (Y := Y) f)‖ ≤ _
    rw [one_mul, embedding_norm, ← embedding_norm.{w}, Functor.map_preimage]
  refine (presentation.hom _ _).normal_of_family (presentation.hom _ _)
    (fun V => WStar.Hilbert.duality (HilbertCat.of ℂ (bordisms.HSHom partitionFunction V X.obj))
      (HilbertCat.of ℂ (bordisms.HSHom partitionFunction V Y.obj))) m hb
    (singletonPoint.{s} X Y) (singletonPoint_normal.{s} X Y)
    (singletonPoint_ext.{s} X Y) ?_
  intro V
  have h : (fun f => singletonPoint.{s} X Y V (m f)) = singletonPoint.{w} X Y V := by
    funext f
    change vNEvaluation X Y V (embedding.{s}.preimage (embedding.{s}.map _)) = _
    rw [Functor.preimage_map]
    rfl
  rw [h]
  exact singletonPoint_normal.{w} X Y V

attribute [local irreducible] presentation embedding

theorem normal_embedding_large :
    vNPresentation.Normal presentation (embedding.{w} (bordisms := bordisms) (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)) :=
  WStar.Presentation.NormalOn.normal (preduals₁ := presentation.{0}) (preduals₂ := presentation.{w})
    (i := embedding.{0}) (F := embedding.{w}) (normal_reembed.{w,0}) normal_embedding

theorem normal_embedding_preimage :
    (presentation.hom (embedding.{w}.obj X) (embedding.{w}.obj Y)).Normal
      (vNPresentation.hom X Y) embedding.{w}.preimage :=
  normal_reembed.{0,w} X Y

end Wormholes.TracePairingData.CBU
