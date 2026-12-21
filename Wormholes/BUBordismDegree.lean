module

public import Wormholes.BUBordismGroup
public import Wormholes.BUConjugateLimit
public import Wormholes.BUSectorIndex

/-!
# The bordism grading of the completed category

The simultaneous regular representation cannot create an arrow between
unrelated boundaries. Each nonzero matrix entry still lies over an
actual bordism. This gives orthogonality of homogeneous objects, and
an intrinsic degree for every simple object, including projection images
on infinite sums.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} {A B : Obj}

local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)

theorem nonempty_of_nonzero_double (cylinders : bordisms.CylinderSemigroup)
    {t : vNHom partitionFunction traceFolds A B}
    (hne : t.val ≠ 0) : Nonempty (bordisms.Hom A B) := by
  by_contra h
  have hz (x : bordisms.HSHom partitionFunction A B) : x = 0 := by
    induction x using (bordisms.homKernel partitionFunction A B).induction_ket with
    | hclosed => exact isClosed_eq continuous_id continuous_const
    | hzero => rfl
    | hadd x y hx hy => rw [hx, hy, add_zero]
    | hsmul c x hx => rw [hx, smul_zero]
    | hket f => exact (h ⟨f⟩).elim
  have he : t = 0 := by
    apply double_source_ext (cylinders := cylinders) partitionFunction traceFolds
    apply ContinuousLinearMap.ext
    exact fun x => hz _
  exact hne (by rw [he]; rfl)

/-- A nonzero morphism A ⟶ B in the completion implies [A] = [B]
in the bordism group, by the existence of a bordism from A to B. -/
theorem nonempty_of_nonzero_embedding (cylinders : bordisms.CylinderSemigroup)
    {f : embedding.{w}.obj d[A] ⟶ embedding.{w}.obj d[B]} (hf : f ≠ 0) : Nonempty (bordisms.Hom A B) := by
  obtain ⟨i,j,hij⟩ := nonzero_entry hf
  exact nonempty_of_nonzero_double cylinders (t := BUSum.entry f.val i j) hij

/-- Degrees are tested on the nonzero maps from the ambient boundary labels.
A zero support has every degree. -/
def HasBordismDegree (X : CBU.{w} bordisms partitionFunction traceFolds) (boundaryOps : BoundaryOps kets)
    (a : boundaryOps.BordismGroup) : Prop :=
  ∀ i : X.ambient.Index, X.summandToImage i ≠ 0 → boundaryOps.bordismClass (X.ambient.summand i) = a

theorem embedding_degree (boundaryOps : BoundaryOps kets) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (A : Obj) :
    HasBordismDegree (embedding.{w}.obj (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)) boundaryOps
      (boundaryOps.bordismClass A) :=
  fun _ _ => rfl

variable {a b : boundaryOps.BordismGroup}

theorem HasBordismDegree.eq_of_nonzero (hx : X.HasBordismDegree boundaryOps a)
    (hy : Y.HasBordismDegree boundaryOps b) {f : X ⟶ Y} (hf : f ≠ 0) : a = b := by
  have ht : ∃ i j, X.summandToImage i ≫ f ≫ dagger (Y.summandToImage j) ≠ 0 := by
    by_contra! h
    apply hf
    apply summandToImage_ext
    intro i j
    rw [h]
    simp
  obtain ⟨i,j,hij⟩ := ht
  have hi : X.summandToImage i ≠ 0 := by
    intro h
    apply hij
    rw [h, Limits.zero_comp]
  have hj : Y.summandToImage j ≠ 0 := by
    intro h
    apply hij
    rw [h]
    simp
  rw [← hx i hi, ← hy j hj, boundaryOps.bordismClass_eq_iff]
  exact nonempty_of_nonzero_embedding cylinders hij

theorem HasBordismDegree.orthogonal (hx : X.HasBordismDegree boundaryOps a)
    (hy : Y.HasBordismDegree boundaryOps b) (hne : a ≠ b) (f : X ⟶ Y) : f = 0 :=
  by_contra fun h => hne (hx.eq_of_nonzero hy h)

/-- Intrinsic test with arbitrary arrows from original boundary objects. -/
theorem hasBordismDegree_iff :
    X.HasBordismDegree boundaryOps a ↔ ∀ B (f : embedding.{w}.obj d[B] ⟶ X), f ≠ 0 →
      boundaryOps.bordismClass B = a :=
  ⟨fun hx B _ hf => (embedding_degree boundaryOps partitionFunction traceFolds B).eq_of_nonzero hx hf,
    fun h i => h _ (X.summandToImage i)⟩

theorem HasBordismDegree.of_retract (hy : Y.HasBordismDegree boundaryOps b)
    (i : X ⟶ Y) (r : Y ⟶ X) (hi : i ≫ r = 𝟙 X) : X.HasBordismDegree boundaryOps b := by
  rw [hasBordismDegree_iff] at hy ⊢
  intro A f hf
  apply hy A (f ≫ i)
  intro h
  exact hf (by rw [← Category.comp_id f, ← hi, ← Category.assoc, h, Limits.zero_comp])

theorem IsSector.existsUnique_bordismDegree (hx : IsSector X) (boundaryOps : BoundaryOps kets) :
    ∃! a, X.HasBordismDegree boundaryOps a := by
  obtain ⟨T,_,v,_,hv⟩ := hx.exists_unitary_from_minimalProjector cylinders
  have ht : (ofProjector.{w} T).HasBordismDegree boundaryOps (boundaryOps.bordismClass T.obj) :=
    fun _ _ => rfl
  have hx' := ht.of_retract (dagger v) v hv
  exact ⟨_, hx', fun _ ha => ha.eq_of_nonzero hx' hx.1⟩

def IsSector.bordismDegree (hx : IsSector X) (boundaryOps : BoundaryOps kets) : boundaryOps.BordismGroup :=
  (hx.existsUnique_bordismDegree boundaryOps).choose

theorem IsSector.hasBordismDegree (hx : IsSector X) (boundaryOps : BoundaryOps kets) :
    X.HasBordismDegree boundaryOps (hx.bordismDegree boundaryOps) :=
  (hx.existsUnique_bordismDegree boundaryOps).choose_spec.1

/-- Any ambient boundary that contains the sector computes the same degree. -/
theorem IsSector.bordismDegree_eq (hx : IsSector X) (boundaryOps : BoundaryOps kets)
    {f : X ⟶ embedding.{w}.obj d[A]} (hf : f ≠ 0) :
    hx.bordismDegree boundaryOps = boundaryOps.bordismClass A :=
  (hx.hasBordismDegree boundaryOps).eq_of_nonzero (embedding_degree boundaryOps partitionFunction traceFolds
    A) hf

theorem IsSector.bordismDegree_iso (hx : IsSector X) (hy : IsSector Y)
    (boundaryOps : BoundaryOps kets) (e : X ≅ Y) : hx.bordismDegree boundaryOps =
      hy.bordismDegree boundaryOps := by
  apply (hx.hasBordismDegree boundaryOps).eq_of_nonzero (hy.hasBordismDegree boundaryOps) (f := e.hom)
  intro h
  exact hx.1 (by rw [← e.hom_inv_id, h, Limits.zero_comp])

theorem degree_resolution (boundaryOps : BoundaryOps kets) (X : CBU.{w} bordisms partitionFunction traceFolds) :
    ∃ d : SectorResolution X, ∀ i : d.occurrences, IsSector (ofProjector.{w} i.val.obj) ∧
      (ofProjector.{w} i.val.obj).HasBordismDegree boundaryOps (boundaryOps.bordismClass i.val.obj.obj) := by
  obtain ⟨d⟩ := atomic cylinders X
  exact ⟨d, fun i => ⟨d.sector cylinders i, fun _ _ => rfl⟩⟩

end Wormholes.TracePairingData.CBU
