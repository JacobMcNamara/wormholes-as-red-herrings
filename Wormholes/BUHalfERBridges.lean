module

public import Wormholes.BUIncoming
public import Wormholes.BUBridge
public import Wormholes.BUSectorOperators

/-!
# The two factors in the μ-summand of (7.58)

For spatial manifolds B and A the two spaces are ⟨⟨μ|B⟩⟩ = ℋ_B^μ
and ⟨⟨A|μ⟩⟩. We compute the morphisms using the chosen minimal
projector with image μ. The embedding into the W*-Cauchy completion
is fully faithful. The dagger identifies ⟨⟨A|μ⟩⟩ antiunitarily with
⟨⟨μ|A⟩⟩.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) {i : sectors.Index} {A : Obj}

/-- The object of 𝒞_BU prepared by the spatial manifold A in §7, written A in the paper.
Here we present it as the image of the identity projector on A.
The equality with the image under 𝒞_BU^vN → 𝒞_BU is `prepared_eq_embedding`. -/
abbrev prepared (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (A : Obj) :=
  ofProjector.{w} (identityProjector partitionFunction traceFolds A)

/-- The μ-sector Hilbert space ℋ_A^μ = ⟨⟨μ|A⟩⟩ of (7.56). -/
abbrev HomFromSector (i : sectors.Index) (A : Obj) :=
  sectorHilbert sectors cylinders i (prepared.{w} partitionFunction traceFolds A)

/-- The second factor ⟨⟨A|μ⟩⟩ before identifying it with ℋ_{Ā}^{μ̄}. -/
abbrev HomToSector (i : sectors.Index) (A : Obj) :=
  (incoming (sector_simple.{w} sectors cylinders i) (prepared.{w} partitionFunction traceFolds A)).space

/-- Express x : μ ⟶ A in the category of images of projectors. -/
def compressFromSector (x : HomFromSector.{w} sectors cylinders i A) : ProjectorHomFromSector sectors i A :=
  imageCompress.{w} (X := sectors.rep i) (Y := identityProjector partitionFunction traceFolds A) x

/-- Express the adjoint of x : A ⟶ μ in the category of images of projectors. -/
def compressToSectorDagger (x : HomToSector.{w} sectors cylinders i A) : ProjectorHomFromSector sectors i A :=
  compressFromSector.{w} sectors cylinders (i := i) (A := A) (dagger x)

theorem imageEmbedding_compressFromSector (x : HomFromSector.{w} sectors cylinders i A) :
    imageEmbedding.{w}.map (compressFromSector sectors cylinders x) = x :=
  imageMap_compress (X := sectors.rep i) (Y := identityProjector partitionFunction traceFolds A) x

set_option maxHeartbeats 450000 in
/-- The Schur scalar of the geometric composite equals the sector inner product. -/
theorem compressFromSector_inner (x y : HomFromSector.{w} sectors cylinders i A) :
    sectors.scalar cylinders (compressFromSector sectors cylinders y ≫ imageDagger partitionFunction traceFolds
      (compressFromSector sectors cylinders x)) = inner ℂ x y := by
  apply sectors.scalar_eq cylinders
  apply (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds)).map_injective
  have hs : imageEmbedding.{w}.map (inner ℂ x y • 𝟙 (sectors.rep i)) =
      inner ℂ x y • 𝟙 (sector.{w} sectors i) :=
    map_smul (imageHomEquiv.{w} (sectors.rep i) (sectors.rep i)) _ _
  rw [Functor.map_comp, imageEmbedding_dagger, imageEmbedding_compressFromSector,
    imageEmbedding_compressFromSector, hs]
  exact sectorGram_spec (sector_simple.{w} sectors cylinders i) x y

/-- Taking the adjoint of a morphism A ⟶ μ reverses the pairing. -/
theorem compressToSectorDagger_inner (x y : HomToSector.{w} sectors cylinders i A) :
    sectors.scalar cylinders (compressToSectorDagger sectors cylinders x ≫ imageDagger partitionFunction
      traceFolds (compressToSectorDagger sectors cylinders y)) = inner ℂ x y :=
  compressFromSector_inner.{w} sectors cylinders (i := i) (A := A) (dagger y) (dagger x)

theorem compressFromSector_surjective (i : sectors.Index) (A : Obj) :
    Function.Surjective (compressFromSector.{w} sectors cylinders (i := i) (A := A)) :=
  fun f => ⟨imageMap.{w} f, imageCompress_map.{w} f⟩

theorem compressToSectorDagger_surjective (i : sectors.Index) (A : Obj) :
    Function.Surjective (compressToSectorDagger.{w} sectors cylinders (i := i) (A := A)) := by
  intro f
  obtain ⟨x, hx⟩ := compressFromSector_surjective.{w} sectors cylinders i A f
  refine ⟨dagger x, ?_⟩
  unfold compressToSectorDagger
  rw [dagger_dagger x]
  exact hx

end Wormholes.TracePairingData.CBU
