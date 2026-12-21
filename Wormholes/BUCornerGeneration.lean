module

public import Wormholes.BUGeneration
public import Wormholes.BURepresentation

/-!
# Generation of 𝒞_BU by spatial manifolds (§7)

Each object X is the image of a projection on a sum of spatial
manifolds. Composing the summand inclusions with the projection
onto X gives a strong resolution of the identity of X. These maps
determine every morphism by its matrix entries. Two dagger splittings
of a projection are uniquely unitarily isomorphic over the sum.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds}

set_option maxHeartbeats 700000

/-- The functor object is the ambient Hilbert sum with identity support. -/
theorem inclusion_obj_ofSum (B : BUSum.{w} bordisms partitionFunction traceFolds) : inclusion.obj B =
    ofSum B := rfl

section Image

variable (X)

/-- The canonical inclusion of an image into its ambient Hilbert sum. -/
def ambientι : X ⟶ inclusion.obj X.ambient := by
  unfold inclusion
  dsimp only
  unfold ofSum
  exact ⟨X.projector, X.idempotent, Category.comp_id X.projector⟩

/-- The canonical projection of an ambient Hilbert sum onto the given image. -/
def ambientπ : inclusion.obj X.ambient ⟶ X := by
  unfold inclusion
  dsimp only
  unfold ofSum
  exact ⟨X.projector, Category.id_comp X.projector, X.idempotent⟩

@[simp] theorem dagger_ambientι : dagger X.ambientι = X.ambientπ := by
  apply hom_ext
  unfold inclusion
  dsimp only
  unfold ofSum
  exact X.self

@[simp] theorem dagger_ambientπ : dagger X.ambientπ = X.ambientι := by
  apply hom_ext
  unfold inclusion
  dsimp only
  unfold ofSum
  exact X.self

@[simp] theorem ambientι_π : X.ambientι ≫ X.ambientπ = 𝟙 X :=
  Subtype.ext X.idempotent

@[simp] theorem ambientπ_ι : X.ambientπ ≫ X.ambientι = inclusion.map X.projector := by
  apply hom_ext
  unfold inclusion
  dsimp only
  unfold ofSum
  exact X.idempotent

theorem ambientι_dagger : X.ambientι ≫ dagger X.ambientι = 𝟙 X := by
  rw [dagger_ambientι, ambientι_π]

theorem dagger_ambientι_comp : dagger X.ambientι ≫ X.ambientι = inclusion.map X.projector := by
  rw [dagger_ambientι, ambientπ_ι]

/-- Every arrow fixed by the projector factors uniquely through its image. -/
theorem ambient_factor_unique (f : Y ⟶ inclusion.obj X.ambient) (h : f ≫ inclusion.map X.projector = f) :
    ∃! g : Y ⟶ X, g ≫ X.ambientι = f := by
  refine ⟨f ≫ X.ambientπ, ?_, ?_⟩
  · change (f ≫ X.ambientπ) ≫ X.ambientι = f
    rw [Category.assoc, ambientπ_ι, h]
  · intro g hg
    rw [← hg, Category.assoc, ambientι_π, Category.comp_id]

end Image

/-- Any two isometric inclusions onto the same support admit a unique
intertwining unitary. Its formula is the first inclusion followed by the
adjoint of the second. -/
theorem split_unitary_unique {e : V ⟶ V} (i : X ⟶ V) (j : Y ⟶ V)
    (hi : i ≫ dagger i = 𝟙 X) (hj : j ≫ dagger j = 𝟙 Y)
    (hi' : dagger i ≫ i = e) (hj' : dagger j ≫ j = e) :
    ∃! u : X ⟶ Y, u ≫ j = i ∧ u ≫ dagger u = 𝟙 X ∧ dagger u ≫ u = 𝟙 Y := by
  have h₁ : (i ≫ dagger j) ≫ j = i := by
    rw [Category.assoc, hj', ← hi', ← Category.assoc, hi, Category.id_comp]
  have h₂ : (j ≫ dagger i) ≫ i = j := by
    rw [Category.assoc, hi', ← hj', ← Category.assoc, hj, Category.id_comp]
  refine ⟨i ≫ dagger j, ⟨h₁, ?_, ?_⟩, ?_⟩
  · rw [dagger_comp, dagger_dagger, ← Category.assoc, h₁, hi]
  · rw [dagger_comp, dagger_dagger, ← Category.assoc, h₂, hj]
  · intro v hv
    rw [← hv.1, Category.assoc, hj, Category.comp_id]

/-- The comparison isomorphism of two images is canonical over the
ambient object and has its adjoint as inverse. -/
theorem split_iso_unique {e : V ⟶ V} (i : X ⟶ V) (j : Y ⟶ V)
    (hi : i ≫ dagger i = 𝟙 X) (hj : j ≫ dagger j = 𝟙 Y)
    (hi' : dagger i ≫ i = e) (hj' : dagger j ≫ j = e) :
    ∃! u : X ≅ Y, u.hom ≫ j = i ∧ dagger u.hom = u.inv := by
  obtain ⟨u, ⟨hu, h₁, h₂⟩, uniq⟩ := split_unitary_unique i j hi hj hi' hj'
  refine ⟨⟨u, dagger u, h₁, h₂⟩, ⟨hu, rfl⟩, ?_⟩
  intro v hv
  apply Iso.ext
  exact uniq v.hom ⟨hv.1, by rw [hv.2, v.hom_inv_id], by rw [hv.2, v.inv_hom_id]⟩

section Labels

variable (B : BUSum.{w} bordisms partitionFunction traceFolds)

/-- The inclusion of the ith summand of the ambient sum. -/
def includeSummand (i : B.Index) : embedding.{w}.obj (B.summandObject i) ⟶ inclusion.obj B :=
  inclusion.map (B.includeSummand i)

@[simp] theorem includeSummand_dagger (i : B.Index) :
    includeSummand B i ≫ dagger (includeSummand B i) = 𝟙 (embedding.{w}.obj (B.summandObject i)) :=
  Subtype.ext (B.includeSummand_dagger i)

theorem includeSummand_dagger_ne {i j : B.Index} (h : i ≠ j) :
    includeSummand B i ≫ dagger (includeSummand B j) = 0 :=
  Subtype.ext (B.includeSummand_dagger_ne h)

theorem hasSum_includeSummand_dagger (A : Obj) (x : B.overlapSpace A) :
    HasSum (fun i => (dagger (includeSummand B i) ≫ includeSummand B i).val.val A x) x :=
  B.hasSum_includeSummand_dagger A x

end Labels

/-- Include the ith summand in the sum and then project onto X. -/
def summandToImage (X : CBU.{w} bordisms partitionFunction traceFolds) (i : X.ambient.Index) :
    embedding.{w}.obj (X.ambient.summandObject i) ⟶ X :=
  includeSummand X.ambient i ≫ X.ambientπ

/-- For the resulting maps fᵢ into X, ∑ᵢ fᵢ fᵢ† = id_X in the
strong operator topology. Individual fᵢ need not be isometries. -/
theorem hasSum_summandToImage_dagger (A : Obj) (x : X.ambient.overlapSpace A) :
    HasSum (fun i => (dagger (X.summandToImage i) ≫ X.summandToImage i).val.val A x) (X.projector.val A x) := by
  have s := (X.projector.val A).hasSum (X.ambient.hasSum_includeSummand_dagger A (X.projector.val A x))
  have hp : X.projector.val A (X.projector.val A x) = X.projector.val A x :=
    congrArg (fun k : X.ambient ⟶ X.ambient => k.val A x) X.idempotent
  rw [hp] at s
  change HasSum (fun i => (BUSum.dagger (X.ambient.includeSummand i ≫ X.projector) ≫
    X.ambient.includeSummand i ≫ X.projector).val A x) (X.projector.val A x)
  simp only [BUSum.dagger_comp, X.self, BUSum.comp_apply]
  exact s

/-- The matrix entry of f between two summands is a morphism in 𝒞_BU^vN. -/
theorem summandToImage_comp_dagger (f : X ⟶ Y) (i : X.ambient.Index) (j : Y.ambient.Index) :
    X.summandToImage i ≫ f ≫ dagger (Y.summandToImage j) =
      embedding.{w}.map (X := X.ambient.summandObject i) (Y := Y.ambient.summandObject j)
        (BUSum.entry f.val i j) := by
  apply hom_ext
  change (X.ambient.includeSummand i ≫ X.projector) ≫ f.val ≫
      BUSum.dagger (Y.ambient.includeSummand j ≫ Y.projector) =
    BUSum.amplify.{w} (X := X.ambient.summandObject i) (Y := Y.ambient.summandObject j)
      (BUSum.entry f.val i j)
  rw [BUSum.dagger_comp, Y.self, ← Category.assoc f.val, target_support, Category.assoc,
    ← Category.assoc X.projector, source_support, BUSum.includeSummand_comp_dagger]

/-- The matrix entries determine the morphism. -/
theorem summandToImage_ext {f g : X ⟶ Y}
    (h : ∀ i j, X.summandToImage i ≫ f ≫ dagger (Y.summandToImage j) =
      X.summandToImage i ≫ g ≫ dagger (Y.summandToImage j)) : f = g := by
  apply hom_ext
  apply BUSum.entry_ext
  intro i j
  have e := h i j
  rw [summandToImage_comp_dagger, summandToImage_comp_dagger] at e
  exact embedding.map_injective e

end Wormholes.TracePairingData.CBU
