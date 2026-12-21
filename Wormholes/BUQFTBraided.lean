module

public import Wormholes.BUQFTTransferCoherence
public import WStar.MonoidalComparison

/-!
# Symmetric monoidal factorization and comparison

If the bordism objects generate the source category, a unitary
tensorator with the prescribed restriction is coherent everywhere.
An isomorphism between two lifts which respects the restrictions
is automatically monoidal.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor.Restriction

universe w

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  {C E : Type*} [Category* C] [Category* E]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [Preadditive E] [Linear ℂ E] [DaggerCategory E]
  {𝒵₁ : BordismDaggerFunctor bordisms C} {𝒵₂ : BordismDaggerFunctor bordisms E} {H K : C ⥤ E}
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory E] [SymmetricCategory E]
  (r : Restriction 𝒵₁ 𝒵₂ H) (T : 𝒵₁.UnitarySymmetricMonoidal boundaryOps partitionFunction)
    (L : 𝒵₂.UnitarySymmetricMonoidal boundaryOps partitionFunction)

/-- Compatibility of the restriction with both structural isomorphisms. -/
structure IsMonoidal [H.LaxMonoidal] : Prop where
  unit : ε H ≫ H.map T.unitIso.hom = L.unitIso.hom ≫ (r.app spatial.empty).hom
  product : ∀ A B, ((r.app A).hom ⊗ₘ (r.app B).hom) ≫ μ H (𝒵₁.obj A) (𝒵₁.obj B) ≫
    H.map (T.tensorator A B).hom = (L.tensorator A B).hom ≫ (r.app (disjointUnion.obj A B)).hom

attribute [reassoc] IsMonoidal.unit IsMonoidal.product

variable {A : Type*} [Category* A] {I : A ⥤ C}
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [∀ X Y : E, Norm (X ⟶ Y)] [MonoidalPreadditive E]
  [H.Additive] [H.PreservesDagger]
  {targetStructure₁ : WStar.Presentation E} {targetStructure₂ : WStar.Presentation C}
  (g : WStar.Generates.{w} I) (cover : ∀ X, ∃ Y, I.obj X = 𝒵₁.obj Y)
  (a : targetStructure₂.Normal targetStructure₁ H) (t : targetStructure₁.TensorAction)

include g cover a t

theorem exists_braided (n : 𝒵₂.Nondegenerate targetStructure₁ cylinders) (m : WStar.Tensorator H)
    (e : ∀ X Y, (m.app (𝒵₁.obj X) (𝒵₁.obj Y)).hom = r.product T L X Y) :
    ∃ b : H.Braided, letI := b
      IsUnitary (ε H) ∧ (∀ X Y, IsUnitary (μ H X Y)) ∧ r.IsMonoidal T L := by
  have p (X Y) : ((r.app X).hom ⊗ₘ (r.app Y).hom) ≫ (m.app (𝒵₁.obj X) (𝒵₁.obj Y)).hom ≫
      H.map (T.tensorator X Y).hom = (L.tensorator X Y).hom ≫ (r.app (disjointUnion.obj X Y)).hom := by
    rw [e, r.product_eq]
  let c := m.monoidalOfGenerators g a (r.unit T L) t
    (fun X => by obtain ⟨Y, eq⟩ := cover X; rw [eq]; exact r.unitLeft T L m n p Y)
    (fun X => by obtain ⟨Y, eq⟩ := cover X; rw [eq]; exact r.unitRight T L m n p Y)
    (fun X Y Z => by
      obtain ⟨B, eb⟩ := cover X
      obtain ⟨D, ed⟩ := cover Y
      obtain ⟨W, ew⟩ := cover Z
      rw [eb, ed, ew]
      exact r.assoc T L m n p B D W)
  have swap (X Y) : m.Swap X Y := m.swap_of_generators g a t
    (fun X Y => by
      obtain ⟨B, eb⟩ := cover X
      obtain ⟨D, ed⟩ := cover Y
      rw [eb, ed]
      exact r.swap T L m n p B D) X Y
  let b : H.Braided := { toMonoidal := c.toMonoidal, braided := fun X Y => Eq.symm (swap X Y) }
  exact ⟨b, r.unit_unitary T L, m.unitary, r.unit_eq T L, p⟩

theorem monoidal_comparison [H.LaxMonoidal] [K.LaxMonoidal] (s : Restriction 𝒵₁ 𝒵₂ K)
    (hr : r.IsMonoidal T L) (hs : s.IsMonoidal T L)
    (e : H ⟶ K) (he : ∀ A, (r.app A).hom ≫ e.app (𝒵₁.obj A) = (s.app A).hom) :
    e.IsMonoidal := by
  apply g.isMonoidal a t e
  · apply (cancel_mono (K.map T.unitIso.hom)).mp
    rw [Category.assoc, ← e.naturality, hr.unit_assoc, he, hs.unit]
  intro X Y
  obtain ⟨B, eb⟩ := cover X
  obtain ⟨D, ed⟩ := cover Y
  rw [eb, ed]
  apply (cancel_epi ((r.app B).hom ⊗ₘ (r.app D).hom)).mp
  apply (cancel_mono (K.map (T.tensorator B D).hom)).mp
  simp only [Category.assoc]
  rw [← e.naturality, hr.product_assoc, he, tensorHom_comp_tensorHom_assoc, he, he, hs.product]

end Wormholes.TracePairingData.BordismDaggerFunctor.Restriction
