module

public import Wormholes.AssociativityEquations
public import Wormholes.SectorDecompositionColumn

/-!
# The components of φ_{μν} in 𝒱_{μν}^ρ

Fix input basis vectors eₐ, e_b and the output basis vector e_z
in ℂ^{d_ρ}. The coefficient of e_z in φ_{μν}(eₐ ⊗ e_b) is a
vector in 𝒱_{μν}^ρ, equivalently a morphism ρ → μ ⊔ ν by (8.11).
Composing two such morphisms describes the two sides of the
associativity diagram.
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

variable (tensorators : symmetricLaws.TensoratorMatrices sectors)

abbrev repHSProjector (cylinders : bordisms.CylinderSemigroup) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (i : sectors.Index) :=
  (sectors.rep i).hsProjector cylinders (sectors.minimal i)

abbrev pairHSProjector (i j : sectors.Index) :=
  symmetricLaws.prodHSProjector (repHSProjector cylinders sectors i) (repHSProjector cylinders sectors j)

abbrev tensorMap {X Y V E : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y) (g : V ⟶ E) :=
  symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing f g

/-- The coefficient of e_z in φ_{μν}(eₐ ⊗ e_b), as a morphism ρ → μ ⊔ ν. -/
def tensoratorComponent (i j : sectors.Index) (a : FiberIndex cylinders sectors i)
    (b : FiberIndex cylinders sectors j)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    sectors.rep m ⟶ symmetricLaws.pairObj sectors i j :=
  (symmetricLaws.fusionDecomposition sectors i j).column m fun p h =>
    (symmetricLaws.entryIndex sectors i j p (Fin.cast (congrArg (sectors.d cylinders) h) z) a b).eval tensorators

theorem tensoratorComponent_scalar (i j : sectors.Index) (a : FiberIndex cylinders sectors i)
    (b : FiberIndex cylinders sectors j)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) (p : symmetricLaws.FusionBasisIndex sectors i j)
      (h : m = symmetricLaws.outputSector sectors i j p) :
    sectors.scalar cylinders (symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫
      (symmetricLaws.fusionDecomposition sectors i j).retr p) =
      (symmetricLaws.entryIndex sectors i j p (Fin.cast (congrArg (sectors.d cylinders) h) z) a b).eval
        tensorators :=
  (symmetricLaws.fusionDecomposition sectors i j).column_scalar cylinders m _ p h

/-- Left-associated composite column, before applying the associator. -/
def pathL (i j k : sectors.Index) (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (c : FiberIndex cylinders sectors k)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    sectors.rep m ⟶ symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k) :=
  (symmetricLaws.leftDecomposition sectors i j k).column m fun p h =>
    ∑ r : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j p.1),
      (symmetricLaws.entryIndex sectors i j p.1 r a b).eval tensorators *
      (symmetricLaws.entryIndex sectors (symmetricLaws.outputSector sectors i j p.1) k p.2 (Fin.cast (congrArg
        (sectors.d cylinders) h) z) r c).eval tensorators

/-- Right-associated composite column. -/
def pathR (i j k : sectors.Index) (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (c : FiberIndex cylinders sectors k)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    sectors.rep m ⟶ symmetricLaws.prod (sectors.rep i) (symmetricLaws.pairObj sectors j k) :=
  (symmetricLaws.rightDecomposition sectors i j k).column m fun q h =>
    ∑ r : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j k q.1),
      (symmetricLaws.entryIndex sectors j k q.1 r b c).eval tensorators *
      (symmetricLaws.entryIndex sectors i (symmetricLaws.outputSector sectors j k q.1) q.2 (Fin.cast (congrArg
        (sectors.d cylinders) h) z) a r).eval tensorators

/-- The associativity condition for one triple of simple inputs. -/
def Associates (i j k : sectors.Index) : Prop :=
  ∀ a b c m z, symmetricLaws.pathL sectors tensorators i j k a b c m z ≫
    (symmetricLaws.assocSector sectors i j k).hom =
    symmetricLaws.pathR sectors tensorators i j k a b c m z

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
