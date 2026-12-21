module

public import Wormholes.ImageHomComplete
public import Wormholes.BUCornerGeneration

/-!
# One-boundary projection objects inside the projection completion

A projection on a geometric object acts on the corresponding one-term
Hilbert sum. On morphisms the embedding inserts the original supported
operator as the unique matrix entry, and its inverse extracts that entry.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds}

abbrev baseObject (X : ProjectorImage bordisms partitionFunction traceFolds) :
    CBUvN bordisms partitionFunction traceFolds := ⟨X.obj⟩

/-- Forget the two support equations. Identities become the given projections. -/
def baseMap (f : X ⟶ Y) : baseObject X ⟶ baseObject Y :=
  cornerToVn partitionFunction traceFolds X Y f

theorem baseMap_comp (f : X ⟶ Y) (g : Y ⟶ V) :
    baseMap (f ≫ g) = baseMap f ≫ baseMap g := rfl

theorem baseMap_dagger (f : X ⟶ Y) :
    baseMap (imageDagger partitionFunction traceFolds f) = vNDagger partitionFunction traceFolds (baseMap f) :=
      rfl

/-- The supported one-term Hilbert sum of an old projection object. -/
abbrev ofProjector (X : ProjectorImage bordisms partitionFunction traceFolds) :
    CBU.{w} bordisms partitionFunction traceFolds where
  ambient := BUSum.embedding.obj (baseObject X)
  projector := BUSum.embedding.map (baseMap (𝟙 X))
  idempotent := by rw [← Functor.map_comp, ← baseMap_comp, Category.id_comp]
  self := by rw [← BUSum.embedding_dagger, ← baseMap_dagger, imageDagger_id]

/-- The old support equations persist after amplification on a one-term sum. -/
def imageMap (f : X ⟶ Y) : ofProjector.{w} X ⟶ ofProjector.{w} Y :=
  ⟨BUSum.embedding.map (baseMap f), by
    change BUSum.embedding.map (baseMap (𝟙 X)) ≫ BUSum.embedding.map (baseMap f) =
      BUSum.embedding.{w}.map (baseMap f)
    rw [← Functor.map_comp, ← baseMap_comp, Category.id_comp], by
    change BUSum.embedding.map (baseMap f) ≫ BUSum.embedding.map (baseMap (𝟙 Y)) =
      BUSum.embedding.{w}.map (baseMap f)
    rw [← Functor.map_comp, ← baseMap_comp, Category.comp_id]⟩

/-- The comparison of the original projection category with the completion. -/
def imageEmbedding : ProjectorImage bordisms partitionFunction traceFolds ⥤ CBU.{w} bordisms partitionFunction
    traceFolds where
  obj := ofProjector
  map f := imageMap f
  map_id _ := rfl
  map_comp f g := Subtype.ext (BUSum.embedding.map_comp (baseMap f) (baseMap g))

/-- Extract the only matrix entry, including both support conditions. -/
def imageCompress (F : ofProjector.{w} X ⟶ ofProjector.{w} Y) : X ⟶ Y := by
  let f := BUSum.compress.{w} (X := baseObject X) (Y := baseObject Y) F.val
  have hf : BUSum.embedding.{w}.map f = F.val :=
    BUSum.amplify_compress (X := baseObject X) (Y := baseObject Y) F.val
  have hs : baseMap (𝟙 X) ≫ f = f := by
    apply (BUSum.embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).map_injective
    rw [Functor.map_comp, hf]
    exact F.property.1
  have ht : f ≫ baseMap (𝟙 Y) = f := by
    apply (BUSum.embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).map_injective
    rw [Functor.map_comp, hf]
    exact F.property.2
  exact ⟨f.val, f.property,
    fun A x => congrArg (fun k : baseObject X ⟶ baseObject Y => k.val A x) ht,
    fun A x => congrArg (fun k : baseObject X ⟶ baseObject Y => k.val A x) hs⟩

@[simp] theorem imageCompress_map (f : X ⟶ Y) :
    imageCompress (imageMap.{w} f) = f := by
  apply cornerToVn_injective partitionFunction traceFolds X Y
  exact BUSum.compress_amplify.{w} (baseMap f)

@[simp] theorem imageMap_compress (F : ofProjector.{w} X ⟶ ofProjector.{w} Y) :
    imageMap (imageCompress F) = F :=
  Subtype.ext (BUSum.amplify_compress (X := baseObject X) (Y := baseObject Y) F.val)

instance imageEmbedding_faithful :
    (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).Faithful where
  map_injective {X Y} f g h := by
    change imageMap.{w} f = imageMap.{w} g at h
    simpa only [imageCompress_map] using congrArg imageCompress h

instance imageEmbedding_full :
    (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).Full where
  map_surjective {X Y} f := ⟨imageCompress (X := X) (Y := Y) f,
    imageMap_compress (X := X) (Y := Y) f⟩

@[simp] theorem imageEmbedding_dagger (f : X ⟶ Y) :
    imageEmbedding.{w}.map (imageDagger partitionFunction traceFolds f) =
      dagger (imageEmbedding.{w}.map f) :=
  Subtype.ext (BUSum.embedding_dagger (baseMap f))

@[simp] theorem imageEmbedding_norm (f : X ⟶ Y) :
    ‖imageEmbedding.{w}.map f‖ = ‖f‖ :=
  BUSum.amplify_norm.{w} (baseMap f)

/-- The comparison induces a complex linear isometric equivalence on each hom space. -/
def imageHomEquiv (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    (X ⟶ Y) ≃ₗᵢ[ℂ] (ofProjector.{w} X ⟶ ofProjector.{w} Y) where
  toFun := imageMap
  invFun := imageCompress
  left_inv := imageCompress_map
  right_inv := imageMap_compress
  map_add' f g := by
    apply hom_ext
    apply BUSum.arrow_ext
    intro A x
    apply lp.ext
    rfl
  map_smul' c f := by
    apply hom_ext
    apply BUSum.arrow_ext
    intro A x
    apply lp.ext
    rfl
  norm_map' := imageEmbedding_norm

/-- The identity projection on a boundary induces the identity on its one-term sum. -/
theorem ofProjector_identity_projector (B : CBUvN bordisms partitionFunction traceFolds) :
    (ofProjector.{w} ((intoIdempotentCompletion partitionFunction traceFolds).obj B)).projector =
      𝟙 (BUSum.embedding.{w}.obj B) :=
  BUSum.embedding.map_id B

theorem eq_ofSum_of_identity (U : CBU.{w} bordisms partitionFunction traceFolds) (h : U.projector =
    𝟙 U.ambient) :
    U = ofSum U.ambient := by
  cases U with
  | mk B p hp hs =>
    change p = 𝟙 B at h
    subst p
    rfl

theorem ofProjector_identity (B : CBUvN bordisms partitionFunction traceFolds) :
    imageEmbedding.{w}.obj ((intoIdempotentCompletion partitionFunction traceFolds).obj B) =
      embedding.{w}.obj B :=
  eq_ofSum_of_identity (ofProjector.{w} ((intoIdempotentCompletion partitionFunction traceFolds).obj B))
    (ofProjector_identity_projector B)

theorem heq_of_val_heq {U V U' V' : CBU.{w} bordisms partitionFunction traceFolds}
    (h : U = U') (h' : V = V') (f : U ⟶ V) (g : U' ⟶ V') (hv : HEq f.val g.val) :
    HEq f g := by
  subst U' V'
  exact heq_of_eq (hom_ext (eq_of_heq hv))

/-- Including original objects through one-boundary projections yields
the same functor on both objects and arrows as direct inclusion. -/
theorem intoIdempotentCompletion_comp :
    intoIdempotentCompletion partitionFunction traceFolds ⋙ imageEmbedding.{w} = embedding.{w} := by
  refine CategoryTheory.Functor.hext (fun B => ofProjector_identity.{w} B) ?_
  intro B C f
  exact heq_of_val_heq (ofProjector_identity.{w} B) (ofProjector_identity.{w} C) _ _ HEq.rfl

end Wormholes.TracePairingData.CBU
