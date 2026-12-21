module

public import Wormholes.TensoratorComponents

/-!
# Summing one unitor among three tensor factors

Two identities remove the intermediate coordinate. The first uses the
expansion of an arrow in a direct sum of copies of a single simple object. The second
uses a unit insertion on each outgoing simple summand.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

variable {X Y : ProjectorImage bordisms partitionFunction traceFolds} {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem sum_single_piece (cylinders : bordisms.CylinderSemigroup)
    (i : sectors.Index) (a : FiberIndex cylinders sectors i)
    (E : ∀ j, FiberIndex cylinders sectors j → (sectors.rep j ⟶ X) →ₗ[ℂ] V)
    (j : sectors.Index) (hj : j = i) (f : sectors.rep i ⟶ sectors.rep j) (g : sectors.rep j ⟶ X) :
    (∑ r : FiberIndex cylinders sectors j, (if r.val = a.val then sectors.scalar cylinders f else 0) • E j r g) =
      E i a (f ≫ g) := by
  subst j
  rw [Fintype.sum_eq_single a]
  · rw [ite_eq_left (Eq.refl a.val)]
    nth_rw 2 [sectors.scalar_same cylinders f]
    rw [Linear.smul_comp, Category.id_comp, map_smul]
  · intro b hb
    rw [ite_eq_right (show b.val ≠ a.val from fun h => hb (Fin.ext h)), zero_smul]

theorem sum_unit_entries (cylinders : bordisms.CylinderSemigroup) (M : sectors.SectorDecomposition X)
    (i : sectors.Index)
    (h : ∀ p, M.sectorIndex p = i) (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X)
    (E : ∀ j, FiberIndex cylinders sectors j → (sectors.rep j ⟶ X) →ₗ[ℂ] V)
    (v : ∀ p, FiberIndex cylinders sectors (M.sectorIndex p) → ℂ)
    (hv : ∀ p r, v p r = if r.val = a.val then sectors.scalar cylinders (f ≫ M.retr p) else 0) :
    (∑ p, ∑ r, v p r • E (M.sectorIndex p) r (M.incl p)) = E i a f := by
  calc
    _ = ∑ p, E i a ((f ≫ M.retr p) ≫ M.incl p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hv]
      exact sum_single_piece sectors cylinders i a E _ (h p) _ _
    _ = _ := by
      rw [← map_sum]
      simp only [Category.assoc, ← Preadditive.comp_sum, M.total_id, Category.comp_id]

theorem sum_unit_tensoratorComponents (cylinders : bordisms.CylinderSemigroup)
    (M : sectors.SectorDecomposition X)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) (f : X ⟶ Y)
    (v : ∀ p, FiberIndex cylinders sectors (M.sectorIndex p) → ℂ)
    (morphisms : ∀ p, FiberIndex cylinders sectors (M.sectorIndex p) → (sectors.rep m ⟶ Y))
    (hD : ∀ p r, morphisms p r = if h : m = M.sectorIndex p then
      (if z.val = r.val then eqToHom (congrArg sectors.rep h) ≫ M.incl p ≫ f else 0)
      else 0) :
    (∑ p, ∑ r, v p r • morphisms p r) =
      M.column m (fun p h => v p (Fin.cast (congrArg (sectors.d cylinders) h) z)) ≫ f := by
  rw [SectorRepresentatives.SectorDecomposition.column, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : m = M.sectorIndex p
  · let k := Fin.cast (congrArg (sectors.d cylinders) h) z
    rw [dite_eq_left h, Fintype.sum_eq_single k]
    · rw [hD, dite_eq_left h, ite_eq_left (show z.val = k.val from rfl),
        Linear.smul_comp, Category.assoc]
    · intro r hr
      have hn : z.val ≠ r.val := fun e => hr (Fin.ext e.symm)
      rw [hD, dite_eq_left h, ite_eq_right hn, smul_zero]
  · simp only [hD, dite_eq_right h, smul_zero, Finset.sum_const_zero, Limits.zero_comp]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
