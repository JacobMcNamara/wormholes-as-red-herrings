module

public import Wormholes.Atomicity
public import Wormholes.ProjectorSum
public import Wormholes.Schur
public import Wormholes.BUImageEmbedding
public import Wormholes.BUSector

/-!
# Detection by minimal geometric projections

A nonzero matrix has a nonzero entry. Atomicity on the source boundary of
that entry detects it on the image of a minimal projection. This argument
also applies to corners on arbitrary sums, where a compressed label alone
need not be an isometry.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 65000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)

include cylinders in
/-- The original minimal projections remain simple after both completions. -/
theorem sector_of_minimal (A : ProjectorImage bordisms partitionFunction traceFolds) (ha : A.IsMinimal) :
    IsSector (ofProjector.{w} A) := by
  let e := imageHomEquiv.{w} A A
  have eid : e (𝟙 A) = 𝟙 (ofProjector.{w} A) := rfl
  constructor
  · intro h
    have hz : (𝟙 A : A ⟶ A) = 0 := e.injective (eid.trans (h.trans (map_zero e).symm))
    exact ha.2.1 (congrArg (fun g : A ⟶ A => g.val) hz)
  · intro f
    obtain ⟨g,rfl⟩ := e.surjective f
    obtain ⟨c,hc⟩ := ProjectorImage.scalar_end cylinders ha g
    exact ⟨c, by rw [hc, map_smul, eid]⟩

include cylinders in
theorem nonzero_on_minimal {A B : Obj} {leftFamily₁ : bordisms.LeftFamily partitionFunction A B}
    (ht : leftFamily₁ ≠ 0) :
    ∃ leftFamily₂ : bordisms.LeftFamily partitionFunction A A, MinimalProjector partitionFunction traceFolds
      leftFamily₂ ∧
      ∃ (K : Obj) (x : bordisms.HSHom partitionFunction K A), leftFamily₁ K (leftFamily₂ K x) ≠ 0 := by
  let leftFamily₃ : bordisms.LeftFamily partitionFunction A A := fun K => ContinuousLinearMap.id ℂ
    (bordisms.HSHom partitionFunction K A)
  have he : IsProjector partitionFunction traceFolds leftFamily₃ :=
    ⟨inBicommutant_id partitionFunction traceFolds A, fun _ _ => rfl, fun _ => ContinuousLinearMap.adjoint_id⟩
  obtain ⟨s, horth, hs, hleast⟩ := atomicity partitionFunction traceFolds cylinders he
  have hproj : ∀ leftFamily₂ ∈ s, IsProjector partitionFunction traceFolds leftFamily₂ := fun leftFamily₂ hp =>
    (hs leftFamily₂ hp).1.1
  have hjoin : Under leftFamily₃ (projectorJoin partitionFunction s) :=
    hleast _ (projectorJoin_isProjector partitionFunction traceFolds s hproj)
      (fun _ hp => under_projectorJoin partitionFunction s hp)
  by_contra! h
  apply ht
  funext K
  apply ContinuousLinearMap.ext
  intro x
  have hj : projectorJoin partitionFunction s K x = x := hjoin K x
  have hm := (leftFamily₁ K).hasSum (hasSum_projectorJoin partitionFunction traceFolds s hproj horth K x)
  rw [hj] at hm
  have hz : HasSum (fun q : s => leftFamily₁ K (q.val K x)) 0 := by
    have hv : (fun q : s => leftFamily₁ K (q.val K x)) = 0 :=
      funext fun q => h q.val (hs q.val q.property).1 K x
    rw [hv]
    exact hasSum_zero
  exact hm.unique hz

theorem nonzero_entry {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ i j, (BUSum.entry f.val i j).val ≠ 0 := by
  by_contra! h
  apply hf
  apply hom_ext
  apply BUSum.entry_ext
  intro i j
  apply Subtype.ext
  rw [h]
  funext A
  apply ContinuousLinearMap.ext
  intro x
  rfl

/-- The inclusion of a minimal image followed by an embedded operator
is nonzero whenever that operator detects the original projection. -/
theorem minimal_composite_ne {A B : CBUvN bordisms partitionFunction traceFolds} (t : A ⟶ B)
    {leftFamily₂ : bordisms.LeftFamily partitionFunction A.obj A.obj} (hp : IsProjector partitionFunction
      traceFolds leftFamily₂)
    (K : Obj) (x : bordisms.HSHom partitionFunction K A.obj) (hne : t.val K (leftFamily₂ K x) ≠ 0) :
    let U : ProjectorImage bordisms partitionFunction traceFolds := ⟨A.obj,leftFamily₂,hp⟩
    (ambientι (ofProjector.{w} U) : ofProjector.{w} U ⟶ embedding.obj A) ≫
      embedding.{w}.map t ≠ 0 := by
  intro U h
  let z : (BUSum.singleton.{w} A).overlapSpace K :=
    lp.single (E := fun _ : PUnit.{w+1} => bordisms.HSHom partitionFunction K A.obj) 2 PUnit.unit x
  have he := congrArg (fun g : ofProjector.{w} U ⟶ embedding.obj B =>
    g.val.val K z PUnit.unit) h
  change t.val K (leftFamily₂ K (z PUnit.unit)) = 0 at he
  have hz : z PUnit.unit = x := lp.single_apply_self _ _ _
  exact hne (by rwa [hz] at he)

include cylinders in
/-- Morphisms out of geometric minimal images jointly detect every arrow. -/
theorem detected_by_sector {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ (U : ProjectorImage bordisms partitionFunction traceFolds), U.IsMinimal ∧
      ∃ u : ofProjector.{w} U ⟶ X, u ≫ f ≠ 0 := by
  obtain ⟨i,j,ht⟩ := nonzero_entry hf
  obtain ⟨p,hp,K,x,hne⟩ := nonzero_on_minimal cylinders (traceFolds := traceFolds) ht
  let U : ProjectorImage bordisms partitionFunction traceFolds := ⟨X.ambient.summand i,p,hp.1⟩
  let v : ofProjector.{w} U ⟶ embedding.obj (X.ambient.summandObject i) :=
    ambientι (ofProjector.{w} U)
  refine ⟨U, hp, v ≫ X.summandToImage i, ?_⟩
  intro h
  have hz : v ≫ X.summandToImage i ≫ f ≫ dagger (Y.summandToImage j) = 0 := by
    rw [← Category.assoc, ← Category.assoc, h]
    simp
  rw [summandToImage_comp_dagger] at hz
  exact minimal_composite_ne.{w} (A := X.ambient.summandObject i) (B := Y.ambient.summandObject j)
    (BUSum.entry f.val i j) hp.1 K x hne hz

include cylinders in
/-- Every nonzero object receives an isometric inclusion of a geometric sector. -/
theorem contains_sector (hx : (𝟙 X : X ⟶ X) ≠ 0) :
    ∃ U : ProjectorImage bordisms partitionFunction traceFolds, U.IsMinimal ∧
      ∃ u : ofProjector.{w} U ⟶ X, u ≫ dagger u = 𝟙 (ofProjector.{w} U) := by
  obtain ⟨U,hU,v,hv⟩ := detected_by_sector cylinders hx
  rw [Category.comp_id] at hv
  obtain ⟨c,_,hc⟩ := (sector_of_minimal.{w} cylinders U hU).normalize hv
  exact ⟨U,hU,c • v,hc⟩

include cylinders in
/-- Every μ-sector is unitarily isomorphic to an image on one boundary. -/
theorem IsSector.exists_unitary_from_minimalProjector (hx : IsSector X) :
    ∃ U : ProjectorImage bordisms partitionFunction traceFolds, U.IsMinimal ∧
      ∃ u : ofProjector.{w} U ⟶ X, u ≫ dagger u = 𝟙 (ofProjector.{w} U) ∧
        dagger u ≫ u = 𝟙 X := by
  obtain ⟨U,hU,v,hv⟩ := detected_by_sector cylinders hx.1
  rw [Category.comp_id] at hv
  exact ⟨U,hU,(sector_of_minimal.{w} cylinders U hU).unitary_of_nonzero hx hv⟩

end Wormholes.TracePairingData.CBU
