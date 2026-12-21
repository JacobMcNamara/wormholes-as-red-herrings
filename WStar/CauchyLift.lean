module

public import WStar.SumFunctor
public import WStar.Generation
public import WStar.Completion

/-!
# Realizing a dagger retract of an orthogonal sum

A lift records a source object as a retract of a sum and a target
splitting of the transported projection. For a Cauchy complete target
such a lift exists for every resolved object.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]
  [DaggerCategory A] [DaggerCategory C] [DaggerCategory D]
  [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]

/-- Compatible realizations of one object as a dagger retract in the
source and in the target. -/
structure CauchyLift (I : A ⥤ C) [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ]
    [I.PreservesDagger] (F : A ⥤ D) [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
    (preduals₁ : Presentation D) (X : C) where
  sum : SumPair.{w} I F
  sourceIsometry : X ⟶ sum.src
  hr : sourceIsometry ≫ dagger sourceIsometry = 𝟙 X
  obj : D
  targetIsometry : obj ⟶ sum.tgt
  hs : targetIsometry ≫ dagger targetIsometry = 𝟙 obj
  support : dagger targetIsometry ≫ targetIsometry = sum.map sum preduals₁ (dagger sourceIsometry ≫
    sourceIsometry)

namespace CauchyLift

variable {I : A ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {F : A ⥤ D} [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  {preduals₂ : Presentation C} {preduals₁ : Presentation D} {X Y Z : C}
  (h : preduals₂.NormalOn preduals₁ I F)

include h in
theorem exists_of_resolution (c : IsCauchyComplete.{w} D) (R : Resolution.{w} I X) :
    Nonempty (CauchyLift.{w} I F preduals₁ X) := by
  obtain ⟨V, v, hv⟩ := c.sums R.Index (fun i => F.obj (R.label i))
  let S : SumPair.{w} I F := ⟨R.Index, R.label, R.sum, V, R.inclusion, v, R.hu, hv⟩
  let p := S.map S preduals₁ (dagger R.isometry ≫ R.isometry)
  have hi : p ≫ p = p := by
    unfold p
    rw [← S.map_comp S S h, Category.assoc, ← Category.assoc R.isometry, R.hr, Category.id_comp]
  have hs : dagger p = p := by
    unfold p
    rw [← S.map_dagger S, dagger_comp, dagger_dagger]
  obtain ⟨T, j, hj, hp⟩ := c.splits p hi hs
  exact ⟨⟨S, R.isometry, R.hr, T, j, hj, hp⟩⟩

variable (I F preduals₁)

abbrev singleSum (B : A) : SumPair.{w} I F := {
    Index := PUnit
    label _ := B
    src := I.obj B
    tgt := F.obj B
    sourceInclusion _ := 𝟙 _
    targetInclusion _ := 𝟙 _
    hu := (Resolution.single I B).hu
    hv := (Resolution.single F B).hu }

/-- At a generator one can use identity retracts of one-term sums. -/
def single (B : A) : CauchyLift.{w} I F preduals₁ (I.obj B) where
  sum := singleSum I F B
  sourceIsometry := 𝟙 _
  hr := by simp
  obj := F.obj B
  targetIsometry := 𝟙 _
  hs := by simp
  support := by
    simp only [dagger_id, Category.id_comp]
    exact (SumPair.map_id (singleSum I F B) preduals₁).symm

end CauchyLift
end WStar
