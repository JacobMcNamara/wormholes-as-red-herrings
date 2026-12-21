module

public import Wormholes.BUTensorSectorTest
public import Wormholes.BUDualizable

/-!
# Testing two and three tensor factors on finite sources

Resolve the factors successively in the weak-star topology. In the
three-factor case the first two weak-star sums are tensored on the
right with the identity of the third factor. The proof uses separate
normality and keeps the indicated parenthesization throughout.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 44000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V W : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor tensorMap

/-- Maps out of a tensor product are determined by pairs of maps from finite objects. -/
theorem tensor_ext_finite_sources (f g : X ⊠ Y ⟶ W)
    (h : ∀ {A B : CBU.{w} bordisms partitionFunction traceFolds}, IsFiniteDimensional cylinders A →
      IsFiniteDimensional cylinders B →
      ∀ (a : A ⟶ X) (b : B ⟶ Y), (a ⊠ₘ b) ≫ f = (a ⊠ₘ b) ≫ g) : f = g := by
  obtain ⟨d⟩ := atomic cylinders X
  obtain ⟨e⟩ := atomic cylinders Y
  apply d.tensor_ext_all symmetricLaws e
  intro i j
  have he := h ((d.sector cylinders i).finiteDimensional cylinders) ((e.sector cylinders j).finiteDimensional
    cylinders)
  rw [he]

private theorem agree_on_weak_sum {ι : Type*} {p : ι → (X ⟶ X)} {q : X ⟶ X}
    (hs : HasSum (fun i => weak (p i)) (weak q)) {f g : X ⟶ W}
    (h : ∀ i, p i ≫ f = p i ≫ g) : q ≫ f = q ≫ g := by
  have hf := hasSum_weak_comp (𝟙 X) f hs
  have hg := hasSum_weak_comp (𝟙 X) g hs
  simp only [Category.id_comp, h] at hf
  simp only [Category.id_comp] at hg
  simpa only [fromWeak_weak] using congrArg fromWeak (hf.unique hg)

private theorem agree_on_three_sums {ι κ ν : Type*}
    {x : ι → (X ⟶ X)} {y : κ → (Y ⟶ Y)} {v : ν → (V ⟶ V)}
    (hx : HasSum (fun i => weak (x i)) (weak (𝟙 X)))
    (hy : HasSum (fun j => weak (y j)) (weak (𝟙 Y)))
    (hv : HasSum (fun k => weak (v k)) (weak (𝟙 V)))
    {f g : (X ⊠ Y) ⊠ V ⟶ W}
    (h : ∀ i j k, ((x i ⊠ₘ y j) ⊠ₘ v k) ≫ f = ((x i ⊠ₘ y j) ⊠ₘ v k) ≫ g) :
    f = g := by
  have sx := hasSum_tensorMap_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue (𝟙 V)
    (hasSum_tensorMap_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
      (𝟙 Y) hx)
  rw [tensorMap_id, tensorMap_id] at sx
  rw [← Category.id_comp f, ← Category.id_comp g]
  refine agree_on_weak_sum sx fun i => ?_
  have sy := hasSum_tensorMap_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue (𝟙 V)
    (hasSum_tensorMap_right symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
      (x i) hy)
  refine agree_on_weak_sum sy fun j => ?_
  exact agree_on_weak_sum
    (hasSum_tensorMap_right symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
      (x i ⊠ₘ y j) hv) (h i j)

private theorem agree_on_three_ranges {A B C : CBU.{w} bordisms partitionFunction traceFolds}
    (a : A ⟶ X) (b : B ⟶ Y) (c : C ⟶ V) {f g : (X ⊠ Y) ⊠ V ⟶ W}
    (h : ((a ⊠ₘ b) ⊠ₘ c) ≫ f = ((a ⊠ₘ b) ⊠ₘ c) ≫ g) :
    (((dagger a ≫ a) ⊠ₘ (dagger b ≫ b)) ⊠ₘ (dagger c ≫ c)) ≫ f =
      (((dagger a ≫ a) ⊠ₘ (dagger b ≫ b)) ⊠ₘ (dagger c ≫ c)) ≫ g := by
  rw [tensorMap_comp, tensorMap_comp, Category.assoc, Category.assoc, h]

/-- Triples of sector inclusions are jointly epimorphic for arbitrary resolutions. -/
theorem SectorResolution.triple_ext_all
    (d : SectorResolution X) (e : SectorResolution Y) (s : SectorResolution V)
    {f g : (X ⊠ Y) ⊠ V ⟶ W}
    (h : ∀ (i : d.occurrences) (j : e.occurrences) (k : s.occurrences),
      ((i.val.inclusion ⊠ₘ j.val.inclusion) ⊠ₘ k.val.inclusion) ≫ f = ((i.val.inclusion ⊠ₘ j.val.inclusion) ⊠ₘ k.val.inclusion) ≫ g) :
    f = g := by
  refine agree_on_three_sums symmetricLaws d.normal e.normal s.normal fun i j k => ?_
  exact agree_on_three_ranges symmetricLaws i.val.inclusion j.val.inclusion k.val.inclusion (h i j k)

/-- Finite sources in each of the three tensor factors detect equality of arrows. -/
theorem triple_ext_finite_sources (f g : (X ⊠ Y) ⊠ V ⟶ W)
    (h : ∀ {A B C : CBU.{w} bordisms partitionFunction traceFolds}, IsFiniteDimensional cylinders A →
      IsFiniteDimensional cylinders B →
      IsFiniteDimensional cylinders C → ∀ (a : A ⟶ X) (b : B ⟶ Y) (c : C ⟶ V),
      ((a ⊠ₘ b) ⊠ₘ c) ≫ f = ((a ⊠ₘ b) ⊠ₘ c) ≫ g) : f = g := by
  obtain ⟨d⟩ := atomic cylinders X
  obtain ⟨e⟩ := atomic cylinders Y
  obtain ⟨s⟩ := atomic cylinders V
  apply d.triple_ext_all symmetricLaws e s
  intro i j k
  have he := h ((d.sector cylinders i).finiteDimensional cylinders) ((e.sector cylinders j).finiteDimensional
    cylinders)
    ((s.sector cylinders k).finiteDimensional cylinders)
  rw [he]

end Wormholes.TracePairingData.CBU
