module

public import Wormholes.SourceMappingTorusSpace

/-!
# Periods of the 𝓧-cylinder

All integer powers act on the 𝓧-manifold. On points the fundamental domain
meets every orbit, and the fibers of the underlying projection are
exactly these orbits.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.VerticalAut

open CategoryTheory Set

universe u v h u' v' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {translations : TimeTranslationsOnProduct sources
    SpatialFactor} (a : translations.VerticalAut) {t : ℝ}

def power (t : ℝ) (n : ℤ) : translations.ambient ⟶ translations.ambient :=
  (Aut.of (a.deck t) ^ n).asIso.hom

@[simp] theorem power_zero (t : ℝ) : a.power t 0 = 𝟙 translations.ambient := by
  rw [power, zpow_zero]
  rfl

@[simp] theorem power_one (t : ℝ) : a.power t 1 = (a.deck t).hom := by
  rw [power, zpow_one]

theorem power_add (t : ℝ) (m n : ℤ) :
    a.power t (m+n) = a.power t m ≫ a.power t n := by
  rw [power, add_comm m n, zpow_add]
  rfl

theorem power_sub_one (t : ℝ) (n : ℤ) :
    a.power t (n - 1) ≫ (a.deck t).hom = a.power t n := by
  rw [← a.power_one, ← power_add, sub_add_cancel]

theorem power_coord (t : ℝ) (n : ℤ) (x : translations.ambient.base.space) :
    translations.coordinates ((a.power t n).base x) = (n • t + (translations.coordinates x).1,
      (translations.coordinates x).2) := by
  induction n using Int.induction_on with
  | zero =>
    rw [power_zero,zero_smul,zero_add]
    rfl
  | succ i ih =>
    rw [power_add, power_one,add_zsmul,one_zsmul]
    change translations.coordinates ((a.deck t).hom.base ((a.power t (i : ℤ)).base x)) = _
    rw [a.deck_coord,ih]
    exact Prod.ext (by dsimp; abel) rfl
  | pred i ih =>
    rw [← a.power_sub_one] at ih
    change translations.coordinates ((a.deck t).hom.base ((a.power t (-↑i - 1)).base x)) = _ at ih
    rw [a.deck_coord] at ih
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ih
    rw [sub_zsmul,one_zsmul]
    exact Prod.ext (by dsimp; linarith) h₂

theorem power_injective (t : ℝ) (n : ℤ) :
    Function.Injective (a.power t n).base.toFun := by
  intro x y h
  have e := congrArg translations.coordinates h
  rw [a.power_coord, a.power_coord] at e
  exact translations.coordinates.injective (Prod.ext (add_left_cancel (Prod.mk.inj e).1) (Prod.mk.inj e).2)

theorem timeMod_power (t : ℝ) (n : ℤ) (x : translations.ambient.base.space) :
    translations.timeMod t ((a.power t n).base x) = translations.timeMod t x := by
  simp only [timeMod,a.power_coord,AddCircle.coe_add,AddCircle.coe_zsmul,
    AddCircle.coe_period,smul_zero,zero_add]

theorem timeMod_eq_iff (t : ℝ) (x y : translations.ambient.base.space) :
    translations.timeMod t x = translations.timeMod t y ↔ ∃ n : ℤ, (a.power t n).base x = y := by
  constructor
  · intro e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h₁)
    refine ⟨n,translations.coordinates.injective ?_⟩
    rw [a.power_coord,hn]
    exact Prod.ext (by dsimp; abel) h₂
  · rintro ⟨n,rfl⟩
    exact (a.timeMod_power t n x).symm

theorem exists_power_cylinderRegion (ht : 0 < t) (y : translations.ambient.base.space) :
    ∃ (n : ℤ) (x : (translations.cylinderRegion t).carrier), (a.power t n).base x.val = y := by
  obtain ⟨x,hx⟩ := translations.timeMod_cylinderRegion_surjective ht (translations.timeMod t y)
  obtain ⟨n,hn⟩ := (a.timeMod_eq_iff t _ _).mp hx
  exact ⟨n,x,hn⟩

theorem power_invariant {Y : sources.XManifold} {q : translations.ambient ⟶ Y} (h : (a.deck t).hom ≫ q = q)
    (n : ℤ) : a.power t n ≫ q = q := by
  induction n using Int.induction_on with
  | zero => rw [power_zero, Category.id_comp]
  | succ i ih => rw [power_add,power_one,Category.assoc,h,ih]
  | pred i ih =>
    rwa [← a.power_sub_one,Category.assoc,h] at ih

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.VerticalAut
