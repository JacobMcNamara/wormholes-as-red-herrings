module

public import Wormholes.TensoratorComponents
public import Wormholes.KetAdjoints
public import Wormholes.ProjectionRange
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The extended Hilbert space ℋ̃_A in (9.10)

Let μ = im(P) for a minimal projector P on B. The vector associated
to f ∶ μ → A lies in ℋ_{A ⊔ B̄}. It obeys fP = f, and its squared
Hilbert–Schmidt norm is tr(f†f). Since f†f is scalar on μ, the
inner product of (7.56) has squared norm tr(f†f)/d_μ. Accordingly
we divide this vector by ‖P‖₂ = √d_μ in `basisTensor`.

In the sum ⨁_μ ℋ_A^μ ⊗ ℂ^{d_μ}, expand the second factor in the
standard basis. The direct sum is now indexed by pairs (μ,a).
`CBU.sectorEquiv` gives the unitary comparison with the description
in terms of morphisms of 𝒞_BU.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

open BoundaryOps.SymmetricLaws

namespace SectorRepresentatives
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup)
  {A B C : Obj} {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

/-- The subspace of ℋ_{A ⊔ B̄} cut out by fP = f, for μ = im(P).
Here the norm is the Hilbert–Schmidt norm. -/
abbrev HSFromSector (i : sectors.Index) (A : Obj) :=
  ↥(projSpace (regularR partitionFunction traceFolds (repHSProjector cylinders sectors i).ket A))

/-- A sector μ and a basis index a for its fiber ℂ^{d_μ}. -/
abbrev SectorFiberIndex := Σ i : sectors.Index, FiberIndex cylinders sectors i

/-- The extended Hilbert space ℋ̃_A of (9.10), for any spatial manifold A. -/
abbrev extendedHilbert (A : Obj) := lp (fun d : sectors.SectorFiberIndex cylinders =>
    sectors.HSFromSector cylinders d.1 A) 2

/-- The Hilbert–Schmidt morphism f before division by √d_μ. -/
def sectorKet (f : sectors.rep i ⟶ X) : sectors.HSFromSector cylinders i X.obj :=
  ⟨(repHSProjector cylinders sectors i).outKet f,
    (mem_projSpace _ _).2 ((repHSProjector cylinders sectors i).outKet_compose_ket cylinders f)⟩

@[simp] theorem sectorKet_val (f : sectors.rep i ⟶ X) :
    (sectors.sectorKet cylinders f).val = (repHSProjector cylinders sectors i).outKet f := rfl

@[simp] theorem sectorKet_add (f g : sectors.rep i ⟶ X) :
    sectors.sectorKet cylinders (f+g) = sectors.sectorKet cylinders f + sectors.sectorKet cylinders g :=
  Subtype.ext ((repHSProjector cylinders sectors i).outKet_add f g)

@[simp] theorem sectorKet_smul (c : ℂ) (f : sectors.rep i ⟶ X) :
    sectors.sectorKet cylinders (c • f) = c • sectors.sectorKet cylinders f :=
  Subtype.ext ((repHSProjector cylinders sectors i).outKet_smul c f)

/-- The vector f ⊗ eₐ of the μ summand of (9.10), with the normalization above. -/
def basisTensor (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) :
    sectors.extendedHilbert cylinders X.obj :=
  lp.single 2 (⟨i,a⟩ : sectors.SectorFiberIndex cylinders)
    ((‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • sectors.sectorKet cylinders f)

end SectorRepresentatives
end Wormholes.TracePairingData
