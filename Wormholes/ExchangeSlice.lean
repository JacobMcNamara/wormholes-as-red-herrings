module

public import Wormholes.InsertionSymmetry
public import Wormholes.SplitPair
public import Wormholes.BiSwapSquare

/-!
# Exchange after carrying an external dual in the reference
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical Kronecker

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}

namespace BoundaryOps.SymmetricLaws

/-- The two reassociations of a trailing dual commute with exchanging the leading letters. -/
theorem spectator_headSwap_square {K I J V : ProjectorImage bordisms partitionFunction traceFolds}
    (k : K.HSProjector) (i : I.HSProjector) (j : J.HSProjector) (v : V.HSProjector)
    (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
    symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.assocIso i j (symmetricLaws.dualHSProjector v)).inv ≫
      (symmetricLaws.assocIso k (symmetricLaws.prodHSProjector i j) (symmetricLaws.dualHSProjector v)).inv ≫
        symmetricLaws.tensorMap (symmetricLaws.headSwap k i j).hom (𝟙 (symmetricLaws.dualObj v)) =
      (symmetricLaws.headSwap k i (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector v))).hom ≫
        symmetricLaws.tensorMap (𝟙 I) (symmetricLaws.assocIso k j (symmetricLaws.dualHSProjector v)).inv ≫
          (symmetricLaws.assocIso i (symmetricLaws.prodHSProjector k j)
            (symmetricLaws.dualHSProjector v)).inv := by
  have h := congrArg (fun f =>
    symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.assocIso i j (symmetricLaws.dualHSProjector v)).inv ≫ f ≫
      (symmetricLaws.assocIso i (symmetricLaws.prodHSProjector k j) (symmetricLaws.dualHSProjector v)).inv)
    (symmetricLaws.biSwapSquare_of_pentagon i v k hp j)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  rw [← Category.assoc (symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.assocIso i j
    (symmetricLaws.dualHSProjector v)).inv)
    (symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.assocIso i j (symmetricLaws.dualHSProjector v)).hom)] at h
  simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp,
    Category.id_comp, Iso.inv_hom_id, TensorData.PartialComposition.tensorHom_id,
    Category.id_comp] at h
  exact h

end BoundaryOps.SymmetricLaws

namespace MorphismDiagrams

variable {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ d, Fintype (B d)]
  {x : ∀ d, (X d).HSProjector} {y : ∀ d, (Y d).HSProjector}
  {diagrams : MorphismDiagrams Y B y}

attribute [local irreducible] eval tensor kernelOfHom

/-- Kernel slicing carries a reference map to its tensor with the trailing dual. -/
theorem splitLeft_reference {J O : ProjectorImage bordisms partitionFunction traceFolds}
    (j : J.HSProjector) (o : O.HSProjector) (r : J ⟶ O) {d l : ι}
    (z : X l ⟶ X d) (a : κ) (f : J ⟶ symmetricLaws.prod (X d) (Y a))
    (p : E d × B a → ℂ) (u : E d) :
    splitLeft (x := x) symmetricLaws diagrams o z a (imageDagger partitionFunction traceFolds r ≫ f) p u =
      (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
        (symmetricLaws.tensorMap r (𝟙 (symmetricLaws.dualObj (x l))))).forward
        (splitLeft (x := x) symmetricLaws diagrams j z a f p u) := by
  unfold splitLeft
  change (⟨a, symmetricLaws.dualizeFirstOutput (y a) (x l) o
    ((imageDagger partitionFunction traceFolds r ≫ f) ≫ symmetricLaws.tensorMap (imageDagger partitionFunction
      traceFolds z) (𝟙 _)),
    fun t => p (u,t)⟩ : diagrams.KernelIndex _) =
    ⟨a, imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap r (𝟙 (symmetricLaws.dualObj (x l)))) ≫
      symmetricLaws.dualizeFirstOutput (y a) (x l) j (f ≫ symmetricLaws.tensorMap (imageDagger
        partitionFunction traceFolds z) (𝟙 _)),
      fun t => p (u,t)⟩
  rw [Category.assoc, ← symmetricLaws.dualizeFirstOutput_pre (y a) (x l) j o]
  simp only [BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.dagger_tensorHom,
    imageDagger_id]

namespace TensorInsertion

variable {K I : ProjectorImage bordisms partitionFunction traceFolds}
  (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector)
  (A' : TensorInsertion symmetricLaws sectors I diagrams) (i : I.HSProjector)

/-- Universal insertion commutes with a change of reference. -/
theorem put_reference {J O : ProjectorImage bordisms partitionFunction traceFolds}
    (j : J.HSProjector) (o : O.HSProjector) (f : J ⟶ O) (p : diagrams.KernelIndex J) :
    A.insertFactor k o ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
      f).forward p) =
      (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
        (symmetricLaws.tensorMap (𝟙 K) f)).forward
        (A.insertFactor k j p) :=
  A.adjointPair_forward_reference k j o f p

/-- Insertion at a spectator is universal insertion followed by inverse reassociation. -/
theorem atSpectator_insertFactor {J : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector)
    (l : ι)
    (x : ∀ d, (X d).HSProjector) (p : diagrams.KernelIndex (symmetricLaws.prod J (symmetricLaws.dualObj
      (x l)))) :
    (A.atSpectator k j (symmetricLaws.prodHSProjector k j) (𝟙 _) l x).forward p =
      (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
        (symmetricLaws.assocIso k j (symmetricLaws.dualHSProjector (x l))).inv).forward
        (A.insertFactor k (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector (x l))) p) := by
  unfold atSpectator
  rw [A.adjointPair_forward_factor k]
  simp only [BoundaryOps.SymmetricLaws.spectatorRef,
    BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.tensorHom_id,
    Category.comp_id]
  rfl

/-- The exchange identity survives carrying an independent trailing dual reference. -/
theorem exchanges_atSpectator (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction)
    (traceFolds := traceFolds))
    {e : ℂ} (h : A.Exchanges k A' i e)
    (T : ∀ a, sectors.Resolution (Y a)) {J : ProjectorImage bordisms partitionFunction traceFolds}
    (j : J.HSProjector) (l : ι) (x : ∀ d, (X d).HSProjector)
    (p : diagrams.KernelIndex (symmetricLaws.prod J (symmetricLaws.dualObj (x l))))
    (q : diagrams.KernelIndex (symmetricLaws.prod (symmetricLaws.prod I (symmetricLaws.prod K J))
      (symmetricLaws.dualObj (x l)))) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
      ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
        (symmetricLaws.tensorMap (symmetricLaws.headSwap k i j).hom (𝟙 (symmetricLaws.dualObj (x l))))).forward
          ((A.atSpectator k (symmetricLaws.prodHSProjector i j) (symmetricLaws.prodHSProjector k
            (symmetricLaws.prodHSProjector i j))
            (𝟙 _) l x).forward
            ((A'.atSpectator i j (symmetricLaws.prodHSProjector i j) (𝟙 _) l x).forward p))) q =
      e * diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        ((A'.atSpectator i (symmetricLaws.prodHSProjector k j) (symmetricLaws.prodHSProjector i
          (symmetricLaws.prodHSProjector k j))
          (𝟙 _) l x).forward
          ((A.atSpectator k j (symmetricLaws.prodHSProjector k j) (𝟙 _) l x).forward p)) q := by
  simp_rw [atSpectator_insertFactor]
  rw [A.put_reference, A'.put_reference]
  simp only [← referencePair_comp_forward, Category.assoc]
  rw [symmetricLaws.spectator_headSwap_square k i j (x l) hp, referencePair_comp_forward]
  rw [(diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
    (symmetricLaws.tensorMap (𝟙 I) (symmetricLaws.assocIso k j (symmetricLaws.dualHSProjector (x l))).inv ≫
      (symmetricLaws.assocIso i (symmetricLaws.prodHSProjector k j) (symmetricLaws.dualHSProjector
        (x l))).inv)).adjoint]
  rw [(diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
    (symmetricLaws.tensorMap (𝟙 I) (symmetricLaws.assocIso k j (symmetricLaws.dualHSProjector (x l))).inv ≫
      (symmetricLaws.assocIso i (symmetricLaws.prodHSProjector k j) (symmetricLaws.dualHSProjector
        (x l))).inv)).adjoint]
  exact h T (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector (x l))) p _

end TensorInsertion
end MorphismDiagrams
end Wormholes.TracePairingData
