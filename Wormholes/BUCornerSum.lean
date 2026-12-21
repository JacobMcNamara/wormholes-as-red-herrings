module

public import Wormholes.BUCauchyCompletion
public import Wormholes.BUDiagonal

/-!
# Orthogonal sums in the projection completion

On the ambient sum, take the diagonal projection with the prescribed
component projections. Its image is a sum of the original images. The
identity in this corner is the diagonal projection itself, and the range
projections of the inclusions add up strongly to that identity.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι : Type w} (X : ι → CBU.{w} bordisms partitionFunction traceFolds)

abbrev ambientFamily (i : ι) := (X i).ambient

def sumProj : BUSum.sum (ambientFamily X) ⟶ BUSum.sum (ambientFamily X) :=
  BUSum.diagonal (X := ambientFamily X) (Y := ambientFamily X) (fun i => (X i).projector)
    zero_le_one (fun i => BUSum.projector_norm_le (X i).projector (X i).idempotent (X i).self)

theorem ιSum_sumProj (i : ι) :
    BUSum.ιSum (ambientFamily X) i ≫ sumProj X =
      (X i).projector ≫ BUSum.ιSum (ambientFamily X) i :=
  BUSum.ιSum_diagonal _ _ _ i

theorem sumProj_dagger_ιSum (i : ι) :
    sumProj X ≫ BUSum.dagger (BUSum.ιSum (ambientFamily X) i) =
      BUSum.dagger (BUSum.ιSum (ambientFamily X) i) ≫ (X i).projector :=
  BUSum.diagonal_dagger_ιSum _ _ _ i

theorem sumProj_idempotent : sumProj X ≫ sumProj X = sumProj X := by
  apply BUSum.sum_hom_ext (ambientFamily X)
  intro i
  rw [← Category.assoc, ιSum_sumProj, Category.assoc, ιSum_sumProj,
    ← Category.assoc, (X i).idempotent]

theorem sumProj_self : BUSum.dagger (sumProj X) = sumProj X := by
  apply BUSum.sum_hom_ext (ambientFamily X)
  intro i
  rw [ιSum_sumProj]
  simpa only [BUSum.dagger_comp, BUSum.dagger_dagger, (X i).self] using
    congrArg BUSum.dagger (sumProj_dagger_ιSum X i)

/-- The sum of any small family of objects, including the empty family. -/
abbrev sum : CBU.{w} bordisms partitionFunction traceFolds where
  ambient := BUSum.sum (ambientFamily X)
  projector := sumProj X
  idempotent := sumProj_idempotent X
  self := sumProj_self X

/-- Insert a summand, using its own projection as the identity. -/
def ιSum (i : ι) : X i ⟶ sum X where
  val := (X i).projector ≫ BUSum.ιSum (ambientFamily X) i
  property := by
    constructor
    · rw [← Category.assoc, (X i).idempotent]
    · change (_ ≫ _) ≫ sumProj X = _
      rw [Category.assoc, ιSum_sumProj, ← Category.assoc, (X i).idempotent]

theorem ιSum_val (i : ι) :
    (ιSum X i).val = (X i).projector ≫ BUSum.ιSum (ambientFamily X) i := rfl

@[simp] theorem ιSum_dagger (i : ι) : ιSum X i ≫ dagger (ιSum X i) = 𝟙 (X i) := by
  apply hom_ext
  rw [comp_val, dagger_val, ιSum_val, BUSum.dagger_comp, (X i).self,
    Category.assoc, ← Category.assoc (BUSum.ιSum _ _), BUSum.ιSum_dagger,
    Category.id_comp, (X i).idempotent]
  rfl

theorem ιSum_dagger_ne {i j : ι} (h : i ≠ j) :
    ιSum X i ≫ dagger (ιSum X j) = 0 := by
  apply hom_ext
  rw [comp_val, dagger_val, ιSum_val, ιSum_val, BUSum.dagger_comp, (X j).self,
    Category.assoc, ← Category.assoc (BUSum.ιSum _ _), BUSum.ιSum_dagger_ne _ h, zero_val]
  simp

theorem range_ιSum (i : ι) :
    (dagger (ιSum X i) ≫ ιSum X i).val =
      (BUSum.dagger (BUSum.ιSum (ambientFamily X) i) ≫ BUSum.ιSum (ambientFamily X) i) ≫
        sumProj X := by
  rw [comp_val, dagger_val, ιSum_val, BUSum.dagger_comp, (X i).self,
    Category.assoc, ← Category.assoc (X i).projector, (X i).idempotent,
    Category.assoc, ιSum_sumProj]

/-- Write the direct sum as the image of a projection on Y.
On each ⟨⟨A | Y⟩⟩ the range projections of the summand inclusions
sum strongly to this projection. -/
theorem hasSum_ιSum_dagger (A : Obj) (x : (sum X).ambient.overlapSpace A) :
    HasSum (fun i => (dagger (ιSum X i) ≫ ιSum X i).val.val A x)
      ((sum X).projector.val A x) := by
  simp only [range_ιSum]
  exact ((sumProj X).val A).hasSum (BUSum.hasSum_ιSum_dagger (ambientFamily X) A x)

/-- Every arrow out of the sum is determined by its restrictions. -/
theorem sum_hom_ext {Y : CBU.{w} bordisms partitionFunction traceFolds} {f g : sum X ⟶ Y}
    (h : ∀ i, ιSum X i ≫ f = ιSum X i ≫ g) : f = g := by
  apply hom_ext
  apply BUSum.sum_hom_ext (ambientFamily X)
  intro i
  have e := congrArg Subtype.val (h i)
  change (ιSum X i).val ≫ f.val = (ιSum X i).val ≫ g.val at e
  rw [ιSum_val, ← ιSum_sumProj, Category.assoc, Category.assoc] at e
  change BUSum.ιSum (ambientFamily X) i ≫ (sum X).projector ≫ f.val =
    BUSum.ιSum (ambientFamily X) i ≫ (sum X).projector ≫ g.val at e
  rwa [source_support, source_support] at e

end Wormholes.TracePairingData.CBU
