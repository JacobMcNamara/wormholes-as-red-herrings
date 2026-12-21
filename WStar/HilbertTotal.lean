module

public import WStar.NormalFunctor
public import WStar.HilbertPresentation
public import WStar.OppositeCategory

/-!
# Totality from a normal sum of factorizations

If the identity is a weak-star sum of arrows factoring through a
specified family of objects, the images from that family jointly
generate the value of any normal Hilbert-valued presheaf.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Filter
open scoped WStar.OppositeCategory Topology

namespace WStar.Hilbert

universe v
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  {preduals : Presentation C} {F : Cᵒᵖ ⥤ HilbertCat.{0,v} ℂ} [F.Additive]
  {X : C} {I J : Type*} (U : I → C) (p : J → (X ⟶ X))

/-- Detection of arrows out of the value at X by simple tests. -/
theorem ext_of_factors (normal : preduals.opposite.Normal presentation F)
    (total : Tendsto (fun s : Finset J => preduals.weak (∑ j ∈ s, p j))
      atTop (𝓝 (preduals.weak (𝟙 X))))
    (factors : ∀ j, ∃ i, ∃ a : X ⟶ U i, ∃ b : U i ⟶ X, p j = a ≫ b)
    {Y : HilbertCat.{0,v} ℂ} {g h : F.obj (Opposite.op X) ⟶ Y}
    (eq : ∀ i (a : X ⟶ U i), F.map a.op ≫ g = F.map a.op ≫ h) : g = h := by
  have ht := (normal (Opposite.op X) (Opposite.op X)).tendsto
    (g := fun s : Finset J => (∑ j ∈ s, p j).op) (x := 𝟙 _) total
  rw [F.map_id] at ht
  apply presentation.ext_of_approx ht
  intro s
  rw [op_sum, F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  obtain ⟨i,a,b,hj⟩ := factors j
  rw [hj, op_comp, F.map_comp, Category.assoc, Category.assoc, eq]

theorem total_of_factors (normal : preduals.opposite.Normal presentation F)
    (total : Tendsto (fun s : Finset J => preduals.weak (∑ j ∈ s, p j))
      atTop (𝓝 (preduals.weak (𝟙 X))))
    (factors : ∀ j, ∃ i, ∃ a : X ⟶ U i, ∃ b : U i ⟶ X, p j = a ≫ b)
    (z : F.obj (Opposite.op X))
    (hz : ∀ i (a : X ⟶ U i) (y : F.obj (Opposite.op (U i))),
      inner ℂ (F.map a.op y) z = 0) : z = 0 := by
  let V := F.obj (Opposite.op X)
  let g : V ⟶ V := (innerSL ℂ z).smulRight z
  have hg : g = 0 := by
    refine ext_of_factors U p normal total factors ?_
    intro i a
    rw [Limits.comp_zero]
    apply ContinuousLinearMap.ext
    intro y
    change inner ℂ z (F.map a.op y) • z = 0
    rw [inner_eq_zero_symm.mpr (hz i a y), zero_smul]
  have h : inner ℂ z z • z = 0 := congrArg (fun k : V ⟶ V => k z) hg
  exact (smul_eq_zero.mp h).elim (fun h => inner_self_eq_zero.mp h) id

end WStar.Hilbert
