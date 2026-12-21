module

public import Wormholes.CylinderInsertion
public import Wormholes.ExchangeOuterNaturality

/-!
# The two contractions of ket bordisms

We apply the calculation for three factors with the ket bordism
on the left and then on the right. In the latter case the two
outer factors are Ā, so conjugation enters the calculation.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
universe a u₀ v₀ w₀ r₀ h h'
variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj} {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

namespace BoundaryOps
variable {boundaryOps : BoundaryOps kets} {A X Y T : Obj}

namespace BoundaryGeometry
variable (boundaryGeometry : boundaryOps.BoundaryGeometry)

/-- Exchange the two copies of A in (A ⊔ Ā) ⊔ A and twist the middle Ā. -/
def leftContraction (A : Obj) : CollarContraction boundaryOps A A (kets.bar A)
    (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A) where
  exchangeOuter := boundaryOps.exchangeOuterLeft A (kets.bar A)
  triple a b c := disjointUnion.pair (disjointUnion.pair a b) c
  insert := boundaryOps.insertLeft A
  outerBordism := id
  dag a b c := by rw [disjointUnion.dagger, disjointUnion.dagger]
  comp a b c d e f := by rw [← disjointUnion.interchange, ← disjointUnion.interchange]
  exchangeOuter_natural := boundaryGeometry.exchangeOuterLeft_natural
  last f b c d := by rw [insertLeft, insertLeft, bordisms.assoc, boundaryGeometry.action.post_comp]
  slide := insertLeft_slide boundaryGeometry
  cyl _ _ := rfl
  extend := insertLeft_extend
  split := by
    intro f
    obtain ⟨s,hs,h⟩ := cut_three cylinders f
    refine ⟨s,hs,fun r hr hlt => ?_⟩
    obtain ⟨a,ha⟩ := h r hr hlt
    exact ⟨a, ha, by rw [ha]; exact insertLeft_split r hr a⟩

/-- The properties of conjugation used for the contraction on Ā.
The partial composition identity (A.37) reads
(a ⊔ (b̄)†) ∘ |c⟩_Bord = |a ∘ c ∘ b⟩_Bord. -/
structure ConjugationForContraction (kets : KetBordisms spatial disjointUnion cylinders) where
  conj : ∀ {A B}, bordisms.Hom A B → bordisms.Hom (kets.bar A) (kets.bar B)
  cyl : ∀ A t, 0 < t → conj (cylinders.cyl A t) = cylinders.cyl (kets.bar A) t
  comp : ∀ {A} (f g : bordisms.Hom A A), conj (bordisms.comp f g) = bordisms.comp (conj f) (conj g)
  dag : ∀ {A} (f : bordisms.Hom A A), conj (bordisms.dag f) = bordisms.dag (conj f)
  slide : ∀ {A} (a b c : bordisms.Hom A A),
    bordisms.comp (disjointUnion.pair a (bordisms.dag (conj b))) (kets.ketBordism A A c) =
      kets.ketBordism A A (bordisms.comp (bordisms.comp a c) b)

variable (J : ConjugationForContraction kets)

theorem insertRight_split (r : ℝ) (hr : 0 < r) (a : bordisms.Hom A A)
    (b c d : bordisms.Hom (kets.bar A) (kets.bar A)) :
    boundaryOps.insertRight A (bordisms.comp (cylinders.cyl A (r + (r+r))) (bordisms.dag a))
      (bordisms.comp b c) d =
    bordisms.comp (disjointUnion.pair b (disjointUnion.pair (cylinders.cyl A r) (bordisms.comp (J.conj a)
      (cylinders.cyl (kets.bar A) r))))
      (boundaryOps.insertRight A (cylinders.cyl A r) c d) := by
  have h := J.slide (cylinders.cyl A r) (bordisms.comp (cylinders.cyl A r) (bordisms.dag a)) (cylinders.cyl A r)
  rw [J.comp, J.dag, J.cyl _ _ hr, bordisms.reverse, bordisms.invol, cylinders.self _ _ hr, ← bordisms.assoc,
    ← cylinders.add _ _ _ hr hr, ← cylinders.add _ _ _ (add_pos hr hr) hr, add_assoc] at h
  rw [insertRight, insertRight, ← bordisms.assoc, ← disjointUnion.interchange, h]

/-- In Ā ⊔ (A ⊔ Ā), twist the rightmost Ā and exchange the two copies of Ā. -/
def rightContraction (A : Obj) :
    CollarContraction boundaryOps A (kets.bar A) A (disjointUnion.obj (kets.bar A)
      (disjointUnion.obj A (kets.bar A))) where
  exchangeOuter := boundaryOps.exchangeOuterRight A (kets.bar A)
  triple a b c := disjointUnion.pair c (disjointUnion.pair b a)
  insert := boundaryOps.insertRight A
  outerBordism f := J.conj (bordisms.dag f)
  dag a b c := by rw [disjointUnion.dagger, disjointUnion.dagger]
  comp a b c d e f := by rw [← disjointUnion.interchange, ← disjointUnion.interchange]
  exchangeOuter_natural a b c := boundaryGeometry.exchangeOuterRight_natural c b a
  last f b c d := by rw [insertRight, insertRight, bordisms.assoc, boundaryGeometry.action.post_comp]
  slide := insertRight_slide boundaryGeometry
  cyl s hs := by rw [cylinders.self _ _ hs, J.cyl _ _ hs]
  extend := insertRight_extend
  split := by
    intro f
    obtain ⟨s,hs,h⟩ := cut_three cylinders (bordisms.dag f)
    refine ⟨s,hs,fun r hr hlt => ?_⟩
    obtain ⟨a,ha⟩ := h r hr hlt
    have hr' := add_pos hr (add_pos hr hr)
    refine ⟨J.conj a, ?_, ?_⟩
    · rw [ha, J.comp, J.cyl _ _ hr']
    · have hh := congrArg bordisms.dag ha
      rw [bordisms.invol, bordisms.reverse, cylinders.self _ _ hr'] at hh
      rw [hh]
      exact insertRight_split J r hr a

end BoundaryGeometry

end BoundaryOps
end Wormholes.TracePairingData
