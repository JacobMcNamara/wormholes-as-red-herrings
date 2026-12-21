module

public import Wormholes.BUImageSums
public import Wormholes.BUMatrixCriterion

/-!
# Bounded matrices of morphisms between one-boundary images

The morphisms between two formal families of projection images are
exactly the matrices of original supported arrows whose finite
rectangles have uniformly bounded norms. The dagger transposes the
indices and takes the original projection dagger of each entry.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU.ProjectionFamily

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (X Y : ProjectionFamily.{w} bordisms partitionFunction traceFolds)

abbrev asObject : ImageSums.{w} bordisms partitionFunction traceFolds := X

abbrev Entries := ∀ i j, X.term i ⟶ Y.term j

def entries (f : X.realize ⟶ Y.realize) : X.Entries Y :=
  fun i j => imageCompress (X := X.term i) (Y := Y.term j)
    (sumEntry X.objects Y.objects f i j)

def expandEntries (a : X.Entries Y) : ∀ i j, X.objects i ⟶ Y.objects j :=
  fun i j => imageMap (a i j)

theorem expand_entries (f : X.realize ⟶ Y.realize) :
    X.expandEntries Y (X.entries Y f) = sumEntry X.objects Y.objects f := by
  funext i j
  exact imageMap_compress (X := X.term i) (Y := Y.term j) _

theorem entries_ext {f g : X.realize ⟶ Y.realize} (h : X.entries Y f = X.entries Y g) :
    f = g := by
  have he := congrArg (X.expandEntries Y) h
  rw [expand_entries, expand_entries] at he
  exact sumEntry_ext X.objects Y.objects fun i j => congrFun (congrFun he i) j

theorem entries_dagger (f : X.realize ⟶ Y.realize) (i : X.Index) (j : Y.Index) :
    Y.entries X (dagger f) j i = imageDagger partitionFunction traceFolds (X.entries Y f i j) := by
  apply (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds)).map_injective
  rw [imageEmbedding_dagger]
  have he (A B : ProjectionFamily.{w} bordisms partitionFunction traceFolds) (g : A.realize ⟶ B.realize)
      (k : A.Index) (l : B.Index) :
      imageEmbedding.{w}.map (A.entries B g k l) = sumEntry A.objects B.objects g k l :=
    congrFun (congrFun (A.expand_entries B g) k) l
  rw [he, he]
  exact sumEntry_dagger X.objects Y.objects f i j

def Bound (a : X.Entries Y) (M : ℝ) : Prop :=
  ∀ s t, ‖finiteMatrix X.objects Y.objects (X.expandEntries Y a) s t‖ ≤ M

theorem bound_entries (f : X.realize ⟶ Y.realize) (M : ℝ) :
    X.Bound Y (X.entries Y f) M ↔ ‖f‖ ≤ M := by
  rw [Bound, expand_entries]
  exact (sum_norm_le_iff X.objects Y.objects f M).symm

theorem exists_of_bound (a : X.Entries Y) {M : ℝ} (h : X.Bound Y a M) :
    ∃ f : X.realize ⟶ Y.realize, ‖f‖ ≤ M ∧ X.entries Y f = a := by
  obtain ⟨f,hf,he⟩ := exists_matrix_of_uniform_bound X.objects Y.objects (X.expandEntries Y a) h
  refine ⟨f,hf,?_⟩
  funext i j
  dsimp only [entries]
  rw [he i j]
  exact imageCompress_map (a i j)

def realizedMatrixEquiv : (X.realize ⟶ Y.realize) ≃ {a : X.Entries Y // ∃ M, X.Bound Y a M} :=
  Equiv.ofBijective (fun f => ⟨X.entries Y f,
    ‖f‖, (X.bound_entries Y f _).mpr le_rfl⟩) (by
      constructor
      · intro f g h
        exact X.entries_ext Y (congrArg Subtype.val h)
      · rintro ⟨a,M,h⟩
        obtain ⟨f,_,he⟩ := X.exists_of_bound Y a h
        exact ⟨f,Subtype.ext he⟩)

set_option maxHeartbeats 1200000 in
def matrixEquiv : (X.asObject ⟶ Y.asObject) ≃ {a : X.Entries Y // ∃ M, X.Bound Y a M} :=
  Equiv.trans (α := X.asObject ⟶ Y.asObject) (β := X.realize ⟶ Y.realize)
    InducedCategory.homEquiv (X.realizedMatrixEquiv Y)

end Wormholes.TracePairingData.CBU.ProjectionFamily
