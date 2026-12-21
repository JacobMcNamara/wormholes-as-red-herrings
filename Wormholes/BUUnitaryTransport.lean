module

public import Wormholes.BUNormal
public import WStar.Comparison

/-!
# Transport of baby universe arrows

Isomorphisms of the two endpoints transport arrows by a complex linear
weak-star homeomorphism. Unitary isomorphisms also preserve the norm and
intertwine the dagger. The C*-identity gives the norm equality directly,
including when either endpoint is zero.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}
  (a : X' ≅ X) (b : Y' ≅ Y)

/-- Change both endpoints of an arrow along isomorphisms. -/
def homTransport : (X ⟶ Y) ≃ₗ[ℂ] (X' ⟶ Y') :=
  (Linear.homCongr ℂ a b).symm

theorem homTransport_apply (f : X ⟶ Y) :
    homTransport a b f = a.hom ≫ f ≫ b.inv := rfl

theorem homTransport_symm_apply (f : X' ⟶ Y') :
    (homTransport a b).symm f = a.inv ≫ f ≫ b.hom := by
  exact Category.assoc a.inv f b.hom

private theorem norm_comp_unitary_inv (hb : b.inv = dagger b.hom) (f : X ⟶ Y) :
    ‖f ≫ b.inv‖ = ‖f‖ := by
  have hd : dagger b.inv = b.hom := by rw [hb, dagger_dagger]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← cstar_identity, ← cstar_identity, dagger_comp, hd, Category.assoc,
    b.inv_hom_id_assoc]

theorem homTransport_norm (ha : a.inv = dagger a.hom) (hb : b.inv = dagger b.hom)
    (f : X ⟶ Y) : ‖homTransport a b f‖ = ‖f‖ := by
  rw [homTransport_apply, ← dagger_norm, dagger_comp, ← ha,
    norm_comp_unitary_inv a ha, dagger_norm, norm_comp_unitary_inv b hb]

theorem dagger_homTransport (ha : a.inv = dagger a.hom) (hb : b.inv = dagger b.hom)
    (f : X ⟶ Y) : dagger (homTransport a b f) = homTransport b a (dagger f) :=
  WStar.Comparison.dagger_transport a b ha hb f

/-- Transport along unitaries preserves the operator norm. -/
def homTransportIsometry (ha : a.inv = dagger a.hom) (hb : b.inv = dagger b.hom) :
    (X ⟶ Y) ≃ₗᵢ[ℂ] (X' ⟶ Y') where
  toLinearEquiv := homTransport a b
  norm_map' := homTransport_norm a b ha hb

theorem homTransportIsometry_apply (ha : a.inv = dagger a.hom) (hb : b.inv = dagger b.hom)
    (f : X ⟶ Y) : homTransportIsometry a b ha hb f = homTransport a b f := rfl

theorem continuous_weak_homTransport :
    Continuous fun φ : WeakDual ℂ (Predual X Y) => weak (homTransport a b (fromWeak φ)) :=
  normal_precomp a.hom (g := fun φ => fromWeak φ ≫ b.inv)
    (continuous_weak_postcomp b.inv)

theorem continuous_weak_homTransport_symm :
    Continuous fun φ : WeakDual ℂ (Predual X' Y') =>
      weak ((homTransport a b).symm (fromWeak φ)) :=
  normal_postcomp b.hom (f := fun φ => a.inv ≫ fromWeak φ)
    (continuous_weak_precomp a.inv)

/-- The weak-star homeomorphism on the duals of the two preduals. -/
def weakHomTransport : WeakDual ℂ (Predual X Y) ≃ₜ WeakDual ℂ (Predual X' Y') where
  toFun φ := weak (homTransport a b (fromWeak φ))
  invFun φ := weak ((homTransport a b).symm (fromWeak φ))
  left_inv φ := by simp only [fromWeak_weak, LinearEquiv.symm_apply_apply, weak_fromWeak]
  right_inv φ := by simp only [fromWeak_weak, LinearEquiv.apply_symm_apply, weak_fromWeak]
  continuous_toFun := continuous_weak_homTransport a b
  continuous_invFun := continuous_weak_homTransport_symm a b

@[simp] theorem weakHomTransport_weak (f : X ⟶ Y) :
    weakHomTransport a b (weak f) = weak (homTransport a b f) := by
  change weak (homTransport a b (fromWeak (weak f))) = _
  rw [fromWeak_weak]

@[simp] theorem weakHomTransport_symm_weak (f : X' ⟶ Y') :
    (weakHomTransport a b).symm (weak f) = weak ((homTransport a b).symm f) := by
  change weak ((homTransport a b).symm (fromWeak (weak f))) = _
  rw [fromWeak_weak]

end Wormholes.TracePairingData.CBU
