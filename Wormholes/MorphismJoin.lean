module
public import Wormholes.MorphismSum
public import Wormholes.MorphismPullback

/-!
# Joining systems of supported-arrow diagrams

The joined matrix system is pulled back along matrix coordinates on the
sum of the object families. Defining the coordinate map by sum cases
avoids casts between the two descriptions of its coordinate index family.
-/
@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical
namespace Wormholes.TracePairingData.MorphismDiagrams

universe u
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι κ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} {E' : κ → Type u} [∀ i, Fintype (E i)] [∀ j, Fintype (E' j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}


namespace Link
variable {diagrams₁ : MorphismDiagrams X E x} {diagrams₂ : MorphismDiagrams Y E' y}
  (A : diagrams₁.Link diagrams₂)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} (cylinders :
    bordisms.CylinderSemigroup) (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i)) (U : ∀ j, sectors.Resolution (Y j))

/-- Frame coordinates on the sum family, expressed in the joined coordinate types. -/
def sumCoordinates (i j : ι ⊕ κ) :
    MatrixMorphismPair (sumObj X Y j) (sumObj X Y i) (joinIx E E' j) (joinIx E E' i) →ₗ[ℂ]
      MatrixPair (joinIx E E')
        (joinIx (fun k => (T k).decomposition.Ix cylinders) (fun k => (U k).decomposition.Ix cylinders)) i j :=
  by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact { toFun := fun p => (p.1, (T j).decomposition.operator cylinders (T i).decomposition p.2)
                map_add' := fun p q => Prod.ext rfl (map_add _ p.2 q.2)
                map_smul' := fun c p => Prod.ext rfl (map_smul _ c p.2) }
      | inr j =>
        exact { toFun := fun p => (p.1, (U j).decomposition.operator cylinders (T i).decomposition p.2)
                map_add' := fun p q => Prod.ext rfl (map_add _ p.2 q.2)
                map_smul' := fun c p => Prod.ext rfl (map_smul _ c p.2) }
    | inr i =>
      cases j with
      | inl j =>
        exact { toFun := fun p => (p.1, (T j).decomposition.operator cylinders (U i).decomposition p.2)
                map_add' := fun p q => Prod.ext rfl (map_add _ p.2 q.2)
                map_smul' := fun c p => Prod.ext rfl (map_smul _ c p.2) }
      | inr j =>
        exact { toFun := fun p => (p.1, (U j).decomposition.operator cylinders (U i).decomposition p.2)
                map_add' := fun p q => Prod.ext rfl (map_add _ p.2 q.2)
                map_smul' := fun c p => Prod.ext rfl (map_smul _ c p.2) }

omit [∀ i, Fintype (E i)] [∀ j, Fintype (E' j)] in
@[simp] theorem sumCoordinates_fst (i j : ι ⊕ κ)
    (p : MatrixMorphismPair (sumObj X Y j) (sumObj X Y i) (joinIx E E' j) (joinIx E E' i)) :
    (sumCoordinates cylinders T U i j p).1 = p.1 := by
  cases i <;> cases j <;> rfl

omit [∀ i, Fintype (E i)] [∀ j, Fintype (E' j)] in
theorem sumCoordinates_id (i : ι ⊕ κ) :
    sumCoordinates (E := E) (E' := E') cylinders T U i i (1, 𝟙 (sumObj X Y i)) = (1,1) := by
  cases i with
  | inl i =>
    apply Prod.ext
    · rfl
    · apply Matrix.ext
      intro a b
      change ((T i).decomposition.operator cylinders (T i).decomposition (𝟙 (X i))) a b = _
      have he := congrFun (congrFun ((T i).decomposition.operator_id cylinders) a) b
      by_cases hab : a = b
      · simpa only [sumCoordinates, GramMatch.coordinates_apply, Matrix.one_apply, ite_eq_left hab] using he
      · simpa only [sumCoordinates, GramMatch.coordinates_apply, Matrix.one_apply, ite_eq_right hab] using he
  | inr i =>
    apply Prod.ext
    · rfl
    · apply Matrix.ext
      intro a b
      change ((U i).decomposition.operator cylinders (U i).decomposition (𝟙 (Y i))) a b = _
      have he := congrFun (congrFun ((U i).decomposition.operator_id cylinders) a) b
      by_cases hab : a = b
      · simpa only [sumCoordinates, GramMatch.coordinates_apply, Matrix.one_apply, ite_eq_left hab] using he
      · simpa only [sumCoordinates, GramMatch.coordinates_apply, Matrix.one_apply, ite_eq_right hab] using he

omit [∀ i, Fintype (E i)] [∀ j, Fintype (E' j)] in
theorem sumCoordinates_dagger (i j : ι ⊕ κ)
    (p : MatrixMorphismPair (sumObj X Y j) (sumObj X Y i) (joinIx E E' j) (joinIx E E' i)) :
    sumCoordinates cylinders T U j i (p.1ᴴ, imageDagger partitionFunction traceFolds p.2) =
      ((sumCoordinates cylinders T U i j p).1ᴴ, (sumCoordinates cylinders T U i j p).2ᴴ) := by
  cases i <;> cases j
  all_goals exact Prod.ext rfl (SectorRepresentatives.SectorDecomposition.operator_dagger _ cylinders _ p.2)

theorem sumCoordinates_comp (i j k : ι ⊕ κ)
    (p : MatrixMorphismPair (sumObj X Y j) (sumObj X Y i) (joinIx E E' j) (joinIx E E' i))
    (q : MatrixMorphismPair (sumObj X Y k) (sumObj X Y j) (joinIx E E' k) (joinIx E E' j)) :
    sumCoordinates cylinders T U i k (p.1*q.1, q.2 ≫ p.2) =
      ((sumCoordinates cylinders T U i j p).1 * (sumCoordinates cylinders T U j k q).1,
       (sumCoordinates cylinders T U i j p).2 * (sumCoordinates cylinders T U j k q).2) := by
  cases i <;> cases j <;> cases k
  all_goals exact Prod.ext rfl (SectorRepresentatives.SectorDecomposition.operator_comp _ cylinders _ _ q.2 p.2)

include hi in
omit [∀ i, Fintype (E i)] [∀ j, Fintype (E' j)] in
theorem sumCoordinates_pairing (i j : ι ⊕ κ)
    (p q : MatrixMorphismPair (sumObj X Y j) (sumObj X Y i) (joinIx E E' j) (joinIx E E' i)) :
    ((sumCoordinates cylinders T U i j p).2ᴴ * (sumCoordinates cylinders T U i j q).2).trace =
      inner ℂ ((sumHSProjector x y j).outKet p.2) ((sumHSProjector x y j).outKet q.2) := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (T j).operator_pairing cylinders hi (x j) (x i) (T i).decomposition p.2 q.2
    | inr j => exact (U j).operator_pairing cylinders hi (y j) (x i) (T i).decomposition p.2 q.2
  | inr i =>
    cases j with
    | inl j => exact (T j).operator_pairing cylinders hi (x j) (y i) (U i).decomposition p.2 q.2
    | inr j => exact (U j).operator_pairing cylinders hi (y j) (y i) (U i).decomposition p.2 q.2

/-- Pull the joined matrix diagrams back to supported arrows on the sum family. -/
def join : MorphismDiagrams (sumObj X Y) (joinIx E E') (sumHSProjector x y) where
  hom i j := ((A.diagrams cylinders hi T U).hom i j).comap (sumCoordinates cylinders T U i j)
  identity i := by
    change sumCoordinates cylinders T U i i (1, 𝟙 (sumObj X Y i)) ∈ (A.diagrams cylinders hi T U).hom i i
    rw [sumCoordinates_id]
    exact (A.diagrams cylinders hi T U).identity i
  dagger := by
    intro i j p hp
    change sumCoordinates cylinders T U j i (p.1ᴴ, imageDagger partitionFunction traceFolds p.2) ∈
      (A.diagrams cylinders hi T U).hom j i
    rw [sumCoordinates_dagger]
    exact (A.diagrams cylinders hi T U).dagger _ hp
  comp := by
    intro i j k p q hp hq
    change sumCoordinates cylinders T U i k (p.1*q.1, q.2 ≫ p.2) ∈
      (A.diagrams cylinders hi T U).hom i k
    rw [sumCoordinates_comp]
    exact (A.diagrams cylinders hi T U).comp _ _ hp hq
  gram := by
    intro i j p hp q hq
    have h := (A.diagrams cylinders hi T U).gram
      (sumCoordinates cylinders T U i j p) (sumCoordinates cylinders T U i j q) hp hq
    rw [sumCoordinates_fst, sumCoordinates_fst] at h
    exact h.trans (sumCoordinates_pairing cylinders hi T U i j p q)

omit [∀ i, Fintype (E i)] [∀ j, Fintype (E' j)] in
theorem sumCoordinates_base (i j : ι) :
    sumCoordinates (E := E) (E' := E') cylinders T U (.inl i) (.inl j) =
      GramMatch.coordinates cylinders X T i j := by
  apply LinearMap.ext
  intro p
  rfl

omit [∀ i, Fintype (E i)] [∀ j, Fintype (E' j)] in
theorem sumCoordinates_maps (i : ι) (j : κ) :
    sumCoordinates (E := E) (E' := E') cylinders T U (.inl i) (.inr j) =
      coordinates cylinders T U E E' i j := by
  apply LinearMap.ext
  intro p
  rfl

set_option maxHeartbeats 1000000 in
/-- The base arrow-diagram spaces are unchanged by joining. -/
theorem join_base_eq (i j : ι) : (A.join cylinders hi T U).hom (.inl i) (.inl j) = diagrams₁.hom i j := by
  change (((A.matrix cylinders hi T U).diagrams.hom (.inl i) (.inl j)).comap
    (sumCoordinates cylinders T U (.inl i) (.inl j))) = diagrams₁.hom i j
  rw [(A.matrix cylinders hi T U).base_eq i j, sumCoordinates_base cylinders T U i j]
  exact Submodule.comap_map_eq_of_injective
    (GramMatch.coordinates_injective (E := E) cylinders X T i j) (diagrams₁.hom i j)

set_option maxHeartbeats 1000000 in
/-- The specified mixed arrow spaces are also unchanged. -/
theorem join_maps_eq (i : ι) (j : κ) :
    (A.join cylinders hi T U).hom (.inl i) (.inr j) = A.maps i j := by
  change (((A.matrix cylinders hi T U).diagrams.hom (.inl i) (.inr j)).comap
    (sumCoordinates cylinders T U (.inl i) (.inr j))) = A.maps i j
  rw [(A.matrix cylinders hi T U).maps_eq i j, sumCoordinates_maps cylinders T U i j]
  apply Submodule.comap_map_eq_of_injective
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ ((U j).decomposition.operator_injective cylinders (T i).decomposition h₂)

/-- Every top arrow diagram remains present; joining may add further top arrows. -/
theorem join_top_le (i j : κ) : diagrams₂.hom i j ≤ (A.join cylinders hi T U).hom (.inr i) (.inr j) := by
  intro p hp
  change (p.1, (U j).decomposition.operator cylinders (U i).decomposition p.2) ∈
    (A.matrix cylinders hi T U).diagrams.hom (.inr i) (.inr j)
  exact (A.matrix cylinders hi T U).top_mem _ ((diagrams₂.matrix_mem_iff cylinders hi U i j _).mpr ⟨p,hp,rfl⟩)

end Link
end Wormholes.TracePairingData.MorphismDiagrams
