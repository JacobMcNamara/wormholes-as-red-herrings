module

public import Wormholes.PartitionFunction
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Maps.Basic

/-!
# Axiom 4.4 on the moduli space of closed 𝓧-manifolds

Here `M` indexes the compact boundaryless manifolds and `X m`
is the space of 𝓧-structures on m. Give the set of isomorphism
classes the final topology for the maps x ↦ [(m,x)]. For an
isomorphism-invariant ζ, continuity in x for every fixed m is
equivalent to continuity on this moduli space (§4.1).
-/

@[expose] public noncomputable section

namespace Wormholes.GeometricAmplitude

open Topology
open scoped Classical Topology

variable {M Closed : Type*} {X : M → Type*} [∀ m, TopologicalSpace (X m)]
  (classOf : ∀ m, X m → Closed)

/-- Evaluation from the disjoint union of the spaces of 𝓧-structures. -/
def evaluation (s : Σ m, X m) : Closed := classOf s.1 s.2

/-- The final topology for all class maps x ↦ [(M,x)]. -/
@[instance_reducible] def finalTopology : TopologicalSpace Closed :=
  TopologicalSpace.coinduced (evaluation classOf) inferInstance

/-- Continuity on classes is exactly continuity on each space 𝓧(M). -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] (f : Closed → Y) :
    Continuous[finalTopology classOf, inferInstance] f ↔
      ∀ m, Continuous (fun x => f (classOf m x)) := by
  rw [finalTopology, continuous_coinduced_dom, continuous_sigma_iff]
  rfl

/-- A jointly surjective evaluation presents the final topology as a quotient. -/
theorem isQuotientMap_evaluation (hs : Function.Surjective (evaluation classOf)) :
    letI := finalTopology classOf
    IsQuotientMap (evaluation classOf) := by
  let _ := finalTopology classOf
  exact ⟨⟨rfl⟩, hs⟩

/-- Invariance under representing the same isomorphism class. -/
def ConstantOnClasses {Y : Type*} (ζ : ∀ m, X m → Y) : Prop :=
  ∀ m n (x : X m) (y : X n), classOf m x = classOf n y → ζ m x = ζ n y

/-- Choose representatives (M,x) to descend a family of values. -/
def descend {Y : Type*} (hs : Function.Surjective (evaluation classOf))
    (ζ : ∀ m, X m → Y) (c : Closed) : Y :=
  ζ (hs c).choose.1 (hs c).choose.2

omit [∀ m, TopologicalSpace (X m)] in
/-- Constancy on each 𝓧-isomorphism class removes the choice of representative. -/
theorem descend_apply {Y : Type*} (hs : Function.Surjective (evaluation classOf))
    (ζ : ∀ m, X m → Y) (hζ : ConstantOnClasses classOf ζ) (m : M) (x : X m) :
    descend classOf hs ζ (classOf m x) = ζ m x :=
  hζ _ _ _ _ (hs (classOf m x)).choose_spec

omit [∀ m, TopologicalSpace (X m)] in
theorem descend_unique {Y : Type*} (hs : Function.Surjective (evaluation classOf))
    (ζ : ∀ m, X m → Y) (hζ : ConstantOnClasses classOf ζ) (f : Closed → Y)
    (hf : ∀ m x, f (classOf m x) = ζ m x) : f = descend classOf hs ζ := by
  funext c
  obtain ⟨⟨m,x⟩, rfl⟩ := hs c
  exact (hf m x).trans (descend_apply classOf hs ζ hζ m x).symm

theorem continuous_descend {Y : Type*} [TopologicalSpace Y]
    (hs : Function.Surjective (evaluation classOf)) (ζ : ∀ m, X m → Y)
    (hζ : ConstantOnClasses classOf ζ) (hc : ∀ m, Continuous (ζ m)) :
    Continuous[finalTopology classOf, inferInstance] (descend classOf hs ζ) := by
  apply (continuous_iff classOf _).mpr
  intro m
  simpa only [descend_apply classOf hs ζ hζ] using hc m

/-- Positivity on arbitrary finite lists implies positivity for finitely
supported coefficients, without requiring distinct entries in the lists. -/
theorem finsupp_nonneg_of_fin {I : Type*} (k : I → I → ℂ)
    (h : ∀ (n : ℕ) (f : Fin n → I) (c : Fin n → ℂ),
      0 ≤ (∑ i, ∑ j, star (c i) * c j * k (f i) (f j)).re)
    (c : I →₀ ℂ) :
    0 ≤ (c.sum fun i a => c.sum fun j b => star a * b * k i j).re := by
  let e := (Fintype.equivFin c.support).symm
  have hp := h (Fintype.card c.support) (fun i => (e i).val) (fun i => c (e i))
  have he (v : I → ℂ) : (∑ i, v (e i)) = ∑ i ∈ c.support, v i :=
    (e.sum_comp (fun i : c.support => v i)).trans (Finset.sum_coe_sort _ _)
  have he' : (∑ i, ∑ j, star (c (e i)) * c (e j) * k (e i) (e j)) =
      c.sum (fun i a => c.sum fun j b => star a * b * k i j) := by
    calc
      _ = ∑ i, ∑ j ∈ c.support, star (c (e i)) * c j * k (e i) j := by
        apply Finset.sum_congr rfl
        intro i _
        exact he (fun j => star (c (e i)) * c j * k (e i) j)
      _ = _ := he (fun i => ∑ j ∈ c.support, star (c i) * c j * k i j)
  rw [he'] at hp
  exact hp

section Partition
variable [CommMonoid Closed] [Star Closed] {Boundary : Type*}
  (reflection : ReflectionData Closed Boundary) (ζ : ∀ m, X m → ℂ)

/-- The scalar axioms written entirely on representatives and class equalities.
Finiteness is built into the codomain `ℂ`. Isomorphism invariance is supplied
separately by `ConstantOnClasses`. -/
structure AxiomsOnRepresentatives : Prop where
  continuous : ∀ m, Continuous (ζ m)
  normalized : ∀ m (x : X m), classOf m x = 1 → ζ m x = 1
  multiplicative : ∀ m n p (x : X m) (y : X n) (z : X p),
    classOf p z = classOf m x * classOf n y → ζ p z = ζ m x * ζ n y
  reality : ∀ m n (x : X m) (y : X n),
    classOf n y = star (classOf m x) → ζ n y = star (ζ m x)
  reflectionPositive : ∀ (B : Boundary) (n : ℕ) (f : Fin n → reflection.Filling B)
    (m : Fin n → Fin n → M) (x : ∀ i j, X (m i j)),
    (∀ i j, classOf (m i j) (x i j) = reflection.overlap (f i) (f j)) →
    ∀ c : Fin n → ℂ,
      0 ≤ (∑ i, ∑ j, star (c i) * c j * ζ (m i j) (x i j)).re

/-- The axioms on representatives induce a partition function on classes. -/
def partitionFunction (hs : Function.Surjective (evaluation classOf))
    (hζ : ConstantOnClasses classOf ζ) (h : AxiomsOnRepresentatives classOf reflection ζ) :
    letI := finalTopology classOf
    PartitionFunction reflection := by
  letI := finalTopology classOf
  refine {
    ζ := {
      toFun := descend classOf hs ζ
      map_one' := ?_
      map_mul' := ?_
      map_star' := ?_ }
    continuous_ζ := continuous_descend classOf hs ζ hζ h.continuous
    reflectionPositive := ?_ }
  · obtain ⟨⟨m,x⟩, hx⟩ := hs 1
    change classOf m x = 1 at hx
    rw [← hx, descend_apply classOf hs ζ hζ]
    exact h.normalized m x hx
  · intro a b
    obtain ⟨⟨m,x⟩, rfl⟩ := hs a
    obtain ⟨⟨n,y⟩, rfl⟩ := hs b
    obtain ⟨⟨p,z⟩, hz⟩ := hs (classOf m x * classOf n y)
    change classOf p z = classOf m x * classOf n y at hz
    change descend classOf hs ζ (classOf m x * classOf n y) =
      descend classOf hs ζ (classOf m x) * descend classOf hs ζ (classOf n y)
    rw [← hz, descend_apply classOf hs ζ hζ,
      descend_apply classOf hs ζ hζ, descend_apply classOf hs ζ hζ]
    exact h.multiplicative m n p x y z hz
  · intro a
    obtain ⟨⟨m,x⟩, rfl⟩ := hs a
    obtain ⟨⟨n,y⟩, hy⟩ := hs (star (classOf m x))
    change classOf n y = star (classOf m x) at hy
    change descend classOf hs ζ (star (classOf m x)) =
      star (descend classOf hs ζ (classOf m x))
    rw [← hy, descend_apply classOf hs ζ hζ, descend_apply classOf hs ζ hζ]
    exact h.reality m n x y hy
  · intro B c
    apply finsupp_nonneg_of_fin (fun f g => descend classOf hs ζ (reflection.overlap f g)) _ c
    intro n f a
    let s := fun i j => (hs (reflection.overlap (f i) (f j))).choose
    have hs' : ∀ i j, classOf (s i j).1 (s i j).2 = reflection.overlap (f i) (f j) :=
      fun i j => (hs (reflection.overlap (f i) (f j))).choose_spec
    have hp := h.reflectionPositive B n f (fun i j => (s i j).1)
      (fun i j => (s i j).2) hs' a
    exact hp

@[simp] theorem partitionFunction_apply (hs : Function.Surjective (evaluation classOf))
    (hζ : ConstantOnClasses classOf ζ) (h : AxiomsOnRepresentatives classOf reflection ζ) (m : M) (x : X m) :
    letI := finalTopology classOf
    (partitionFunction classOf reflection ζ hs hζ h).ζ (classOf m x) = ζ m x :=
  descend_apply classOf hs ζ hζ m x

/-- There is exactly one partition function with the prescribed values on representatives. -/
theorem existsUnique_partitionFunction (hs : Function.Surjective (evaluation classOf))
    (hζ : ConstantOnClasses classOf ζ) (h : AxiomsOnRepresentatives classOf reflection ζ) :
    letI := finalTopology classOf
    ∃! Z : PartitionFunction reflection, ∀ m x, Z.ζ (classOf m x) = ζ m x := by
  let _ := finalTopology classOf
  refine ⟨partitionFunction classOf reflection ζ hs hζ h,
    partitionFunction_apply classOf reflection ζ hs hζ h, ?_⟩
  intro Z hZ
  have he : Z.ζ = (partitionFunction classOf reflection ζ hs hζ h).ζ := by
    ext c
    exact congrFun (descend_unique classOf hs ζ hζ Z.ζ hZ) c
  have hext : ∀ Z₁ Z₂ : PartitionFunction reflection, Z₁.ζ = Z₂.ζ → Z₁ = Z₂ := by
    rintro ⟨z₁, _, _⟩ ⟨z₂, _, _⟩ heq
    cases heq
    rfl
  exact hext _ _ he

end Partition

/-- A family represented by continuously varying 𝓧-structures on a fixed manifold
is continuous in the final topology, even if its representative is only
specified on the parameter set. -/
theorem continuousOn_of_representatives {A : Type*} [TopologicalSpace A] (m : M)
    (s : Set A) (xStructure : A → X m) (hs : ContinuousOn xStructure s)
    (c : A → Closed) (hc : ∀ t ∈ s, classOf m (xStructure t) = c t) :
    letI := finalTopology classOf
    ContinuousOn c s := by
  let _ := finalTopology classOf
  have he : Continuous (classOf m) :=
    (continuous_coinduced_rng : Continuous (evaluation classOf)).comp continuous_sigmaMk
  exact (he.comp_continuousOn hs).congr (fun t ht => (hc t ht).symm)

/-- Apply this to c B β = S¹_β × B (B.26). Continuous representatives
on a fixed manifold for each B give continuity of the class for β > 0. -/
theorem continuous_thermalClasses_of_representatives {B : Type*} (c : B → ℝ → Closed)
    (manifold : B → M) (xStructure : ∀ b, ℝ → X (manifold b))
    (hs : ∀ b, ContinuousOn (xStructure b) (Set.Ioi (0 : ℝ)))
    (hc : ∀ b t, 0 < t → classOf (manifold b) (xStructure b t) = c b t) :
    letI := finalTopology classOf
    ∀ b, ContinuousOn (c b) (Set.Ioi (0 : ℝ)) :=
  fun b => continuousOn_of_representatives classOf (manifold b) _ (xStructure b) (hs b) (c b) (hc b)

end Wormholes.GeometricAmplitude
