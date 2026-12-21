module

public import Wormholes.OrderedAssociativity
public import Wormholes.InitialMoments

/-!
# Selecting the ordered nonunit relations in the polynomial system

Keep the Gram equations, the two unit laws, and the exchange laws.
Among the quadratic associativity equations, retain just the selected
orderings. A real point then solves all equations by the geometric
symmetries of triples.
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


open ComplexCoordinates

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

inductive BasicEquation (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
    (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) :
      symmetricLaws.TensoratorEquation sectors → Prop
  | left (i p z a) : BasicEquation symmetricLaws sectors unitorLaws twistLaws (symmetricLaws.unitLEquation
      sectors unitorLaws i p z a)
  | right (i p z a) : BasicEquation symmetricLaws sectors unitorLaws twistLaws (symmetricLaws.unitREquation
      sectors unitorLaws i p z a)
  | exchange (i j q z a b) : BasicEquation symmetricLaws sectors unitorLaws twistLaws
      (symmetricLaws.swapEquation sectors twistLaws i j q z a b)

def basicResiduals : Set (Expr (symmetricLaws.TensoratorEntryIndex sectors)) :=
  {p | (∃ b c d, p = symmetricLaws.gramResidual sectors b c d) ∨
       (∃ q, symmetricLaws.BasicEquation sectors unitorLaws twistLaws q ∧ p =
         symmetricLaws.coherenceResidual sectors q)}

def basicGenerators := components (symmetricLaws.basicResiduals sectors unitorLaws twistLaws)

theorem basic_zero (tensorators : symmetricLaws.TensoratorMatrices sectors)
    (ht : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) :
    ∀ p ∈ symmetricLaws.basicGenerators sectors unitorLaws twistLaws, MvPolynomial.eval
      (symmetricLaws.coordinates sectors tensorators) p = 0 := by
  have hr : ∀ q ∈ symmetricLaws.basicResiduals sectors unitorLaws twistLaws, read (symmetricLaws.coordinates
    sectors tensorators) q = 0 := by
    rintro _ (⟨b,c,d,rfl⟩ | ⟨q,hq,rfl⟩)
    · exact (symmetricLaws.gram_read sectors _ b c d).mpr (symmetricLaws.gram_eval sectors tensorators b c d)
    · apply (symmetricLaws.coherence_read sectors _ tensorators (fun _ => rfl) q).mpr
      cases hq with
      | left i p z a => exact ht.1 i p z a
      | right i p z a => exact ht.2.1 i p z a
      | exchange i j q z a b => exact ht.2.2 i j q z a b
  exact fun _ hp => (eval_components _ _).mpr hr _ (Ideal.subset_span hp)

variable (ord : LinearOrder sectors.Index)

def orderedResiduals : Set (Expr (symmetricLaws.TensoratorEntryIndex sectors)) :=
  {p | ∃ q : symmetricLaws.OrderedTest sectors ord, p = symmetricLaws.coherenceResidual sectors q.val}

def orderedGenerators := symmetricLaws.basicGenerators sectors unitorLaws twistLaws ∪ components
    (symmetricLaws.orderedResiduals sectors ord)

theorem ordered_subset : symmetricLaws.orderedGenerators sectors unitorLaws twistLaws ord ⊆
    symmetricLaws.generators sectors unitorLaws twistLaws := by
  have hb : symmetricLaws.basicResiduals sectors unitorLaws twistLaws ⊆ symmetricLaws.residuals sectors
    unitorLaws twistLaws := by
    rintro _ (hg | ⟨q,hq,rfl⟩)
    · exact Or.inl hg
    · apply Or.inr
      cases hq with
      | left i p z a => exact ⟨⟨_,.left i p z a⟩,rfl⟩
      | right i p z a => exact ⟨⟨_,.right i p z a⟩,rfl⟩
      | exchange i j q z a b => exact ⟨⟨_,.exchange i j q z a b⟩,rfl⟩
  have ho : symmetricLaws.orderedResiduals sectors ord ⊆ symmetricLaws.residuals sectors unitorLaws
    twistLaws := by
    rintro _ ⟨⟨_,i,j,k,q,z,a,b,c,_,_,_,_,_,rfl⟩,rfl⟩
    exact Or.inr ⟨⟨_,.assoc i j k q z a b c⟩,rfl⟩
  exact Set.union_subset (Set.union_subset_union (Set.image_mono hb) (Set.image_mono hb))
    (Set.union_subset_union (Set.image_mono ho) (Set.image_mono ho))

theorem ordered_bound (entryIndex₁ : symmetricLaws.TensoratorEntryIndex sectors × Bool) :
    let J := Ideal.span (symmetricLaws.orderedGenerators sectors unitorLaws twistLaws ord)
    IsSumSq (1 - residueVar J entryIndex₁ * residueVar J entryIndex₁) := by
  rcases entryIndex₁ with ⟨⟨b,r,c⟩,w⟩
  have hm : (symmetricLaws.gramResidual sectors b c c).1 ∈ Ideal.span (symmetricLaws.orderedGenerators sectors
    unitorLaws twistLaws ord) :=
    Ideal.subset_span (Or.inl (Or.inl ⟨_, Or.inl ⟨b,c,c,rfl⟩, rfl⟩))
  simp only [gramResidual] at hm
  exact column_bound _
    (fun j : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
      symmetricLaws.coherent.gluing b.1 b.2 =>
      (⟨b,j,c⟩ : symmetricLaws.TensoratorEntryIndex sectors)) hm r w

theorem coherentTensorators_iff_ordered_point (tri : boundaryOps.Triangles) (hc : boundaryOps.CyclicLaw)
    (hr : boundaryOps.ReversalLaw) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty ↔
      ∃ point : symmetricLaws.TensoratorEntryIndex sectors × Bool → ℝ,
        ∀ p ∈ Ideal.span (symmetricLaws.orderedGenerators sectors unitorLaws twistLaws ord),
          MvPolynomial.eval point p = 0 := by
  constructor
  · intro h
    obtain ⟨point,hv⟩ := (symmetricLaws.coherentTensorators_iff_real_point sectors unitorLaws
      twistLaws).mp h
    exact ⟨point,fun p hp => hv p (Ideal.span_mono (symmetricLaws.ordered_subset sectors unitorLaws
      twistLaws ord) hp)⟩
  · rintro ⟨point,hv⟩
    have hb := (eval_components (symmetricLaws.basicResiduals sectors unitorLaws twistLaws) point).mp
      (fun p hp => hv p (Ideal.span_mono Set.subset_union_left hp))
    have ho := (eval_components (symmetricLaws.orderedResiduals sectors ord) point).mp
      (fun p hp => hv p (Ideal.span_mono Set.subset_union_right hp))
    have hg : symmetricLaws.Gram sectors (coord point) :=
      fun b c d => (symmetricLaws.gram_read sectors point b c d).mp (hb _ (Or.inl ⟨b,c,d,rfl⟩))
    obtain ⟨T,he⟩ := symmetricLaws.exists_parameters_of_gram sectors (coord point) hg
    have heq (q) (hq : symmetricLaws.BasicEquation sectors unitorLaws twistLaws q) : q.Holds T :=
      (symmetricLaws.coherence_read sectors point T he q).mp (hb _ (Or.inr ⟨q,hq,rfl⟩))
    have ht : T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws :=
      ⟨fun i p z a => heq _ (.left i p z a), fun i p z a => heq _ (.right i p z a),
        fun i j q z a b => heq _ (.exchange i j q z a b)⟩
    apply (symmetricLaws.coherentTensorators_iff_finite_ordered sectors unitorLaws twistLaws tri hc hr ord).mpr
    intro s
    exact ⟨T,ht,fun q _ => (symmetricLaws.coherence_read sectors point T he q.val).mp (ho _ ⟨q,rfl⟩)⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
