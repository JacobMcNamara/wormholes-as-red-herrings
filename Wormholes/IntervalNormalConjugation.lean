module

public import Wormholes.IntervalReconstruction
public import Wormholes.HermitianDoubleConjugation
public import Wormholes.AntiunitaryConjugationChange

/-!
# Conjugation using the outward normal on signed intervals

The signed interval example lets us vary the definition of conjugation.
Originally the factor at an endpoint depended on both its normal sign `d`
and its gauge sign `x`. Here it depends only on `d`. The isomorphism
`changeFrame` multiplies by −x at each point. We change the identification
of the output Ā in the ket bordism (3.31) at the same time.

In these coordinates ρ_{Ā^∨} ∘ ρ_A = id_A and (ρ_{Ā}^∨)⁻¹ ∘ ρ_A = θ_A
(`hermitian_product` and `hermitian_dual`), as in the Pin⁺ correction to
(3.19) and (A.6). The twist still enters the trace. The antiunitary of
(4.11) now satisfies 𝒯̂_{Ā} 𝒯̂_A = 1, including for an odd number of points.
Multiplication of 𝒯̂ by a phase alone would leave its square unchanged.

`existence` uses the given functor. `IntervalNormalReconstruction` verifies the
bordism identities and constructs a theory for every admissible partition
function in this example. The calculation concerns signed intervals.

For comparison see Freed–Hopkins (3.33)–(3.34), Stehouwer's thesis
Proposition 4.5.10 and Corollary 5.2.10, and arXiv:2403.02282 Appendix B.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData

universe h
variable {A B C D : SignedPoints}

/-- Use the normal direction for the two sides of the conjugated interval. -/
def barMap (f : sys.Hom A B) : sys.Hom A.bar B.bar := conjugateBordism A.normalSign B.normalSign f

theorem barMap_comp (g : sys.Hom B C) (f : sys.Hom A B) :
    barMap (sys.comp g f) = sys.comp (barMap g) (barMap f) :=
  conjugateBordism_comp A.normalSign B.normalSign C.normalSign g f

theorem barMap_dagger (f : sys.Hom A B) :
    barMap (sys.dag f) = sys.dag (barMap f) := conjugateBordism_dag A.normalSign B.normalSign f

theorem barMap_pair (f : sys.Hom A B) (g : sys.Hom C D) :
    barMap (sys.pair f g) = sys.pair (barMap f) (barMap g) :=
  conjugateBordism_pair A.normalSign B.normalSign C.normalSign D.normalSign f g

theorem barMap_id (A : SignedPoints) :
    barMap (A := A) (B := A) (IntervalDiagram.ident A.pt) = IntervalDiagram.ident A.pt :=
  conjugateBordism_ident A.normalSign

theorem barMap_closed (f : sys.Hom SignedPoints.empty SignedPoints.empty) :
    sys.closed (barMap f) = sys.closed f := rfl

/-- Conjugating twice gives a minus sign at each end of every interval. -/
theorem barMap_twice (f : sys.Hom A B) : barMap (barMap f) = f := by
  change IntervalBordism A.pt B.pt at f
  change conjugateBordism A.normalSign B.normalSign (conjugateBordism A.normalSign B.normalSign f) = f
  have ht : Signed.comp (dualPermutation B.normalSign A.normalSign) (dualPermutation A.normalSign B.normalSign) =
      Signed.twist (A.pt ⊕ B.pt) := by
    apply Signed.ext
    · apply Equiv.ext
      rintro (x | x) <;> rfl
    · funext x
      cases x <;> simp [Signed.comp, dualPermutation, Signed.twist, Int.units_mul_self]
  change conjugateBordism A.normalSign B.normalSign (f.transport (dualPermutation A.normalSign
    B.normalSign)).dag = f
  rw [conjugateBordism_dag B.normalSign A.normalSign, dag_conjugateBordism, ← transport_comp, ht,
    transport_twist_cancel]

/-- The endpoint change is monoidal, and depends on the object before conjugation. -/
def changeFrame (A : SignedPoints) : ops.Iso A.bar A.bar := ⟨Equiv.refl A.pt, fun i => -A.gaugeSign i⟩

theorem changeFrame_pair (A B : SignedPoints) :
    changeFrame (A.sum B) = ops.pair (changeFrame A) (changeFrame B) := by
  apply Signed.ext
  · apply Equiv.ext
    rintro (x | x) <;> rfl
  · funext x
    cases x <;> rfl

theorem changeFrame_twice (A : SignedPoints) :
    ops.comp (changeFrame A.bar)
      (ops.comp (show ops.Iso A.bar.bar A.bar.bar from changeFrame A) (ops.double A)) =
      doubleConjugation A := by
  apply Signed.ext
  · rfl
  · funext x
    change -(-1 * A.gaugeSign x) * (-A.gaugeSign x * -1) = 1
    simp [Int.units_mul_self]

/-- Relabel the ends of the original conjugate by the frame change. -/
theorem barMap_compare (f : sys.Hom A B) :
    barMap f = ops.post (changeFrame B) (ops.pre (changeFrame A) (conjData.conj f)) := by
  erw [simul_eq]
  change IntervalBordism A.pt B.pt at f
  change (f.transport (dualPermutation A.normalSign B.normalSign)).dag =
    (f.transport (dualPermutation (frame A) (frame B))).dag.transport
      (Signed.pair (changeFrame A) (changeFrame B))
  dsimp only [changeFrame, ops, SignedPoints.bar]
  rw [← dag_transport, ← transport_comp]
  have ht : Signed.comp (Signed.pair (⟨Equiv.refl B.pt, fun i => -B.gaugeSign i⟩ : Signed B.pt B.pt)
      (⟨Equiv.refl A.pt, fun i => -A.gaugeSign i⟩ : Signed A.pt A.pt))
      (dualPermutation (frame A) (frame B)) = dualPermutation A.normalSign B.normalSign := by
    apply Signed.ext
    · apply Equiv.ext
      rintro (x | x) <;> rfl
    · funext x
      cases x <;> simp [Signed.comp, Signed.pair, dualPermutation, frame, ← mul_assoc, Int.units_mul_self]
  rw [ht]

/-- Change the ket bordism with the conjugation. Composition, dagger,
disjoint union, closed amplitudes and the reflection pairing stay fixed. -/
def source : Bordisms Circles SignedPoints := { sys with
  ketBordism := fun A B => IntervalDiagram.ketBordism A.normalSign B.pt
  ketBordism_pairing := fun {A _} => IntervalDiagram.ketBordism_pairing A.normalSign }

def collars : source.Cylinders where
  atTime := cylinders.atTime
  append := cylinders.append
  reflect := cylinders.reflect
  union := cylinders.union
  cut := cylinders.cut

def conjugation : Bordisms.Conjugation collars where
  conj := barMap
  cylinder A _ _ := barMap_id A
  natural {A B} := IntervalDiagram.ketBordism_natural A.normalSign B.normalSign

/-- The Hermitian structure ρ_A in the new coordinates. -/
def hermitian (A : SignedPoints) : ops.Iso A A.bar.dual := Signed.twist A.pt

theorem hermitian_compare (A : SignedPoints) :
    hermitian A = ops.comp (inverseDualIso (changeFrame A)) (rho A) := by
  apply Signed.ext
  · rfl
  · funext i
    change -1 = (A.normalSign i * A.normalSign i * -A.gaugeSign i) * A.gaugeSign i
    simp [Int.units_mul_self]

/-- In the notation of HermitianStructure.rho_dual, the right hand side
of the translated (A.6) now has a twist on one leg. -/
theorem hermitian_dual (A : SignedPoints) :
    ops.comp (inverseDualIso (hermitian A.bar)) (hermitian A) =
      ops.comp (eta A.bar.bar) (ops.comp (doubleConjugation A) (ops.twist A)) := by
  apply Signed.ext
  · rfl
  · funext i
    change A.normalSign i * (-1 * A.normalSign i) * -1 * -1 = 1 * (1 * -1)
    simp [Int.units_mul_self]

/-- The composite ρ_{Ā^∨} ∘ ρ_A is the identity. -/
theorem hermitian_product (A : SignedPoints) :
    Signed.comp (hermitian A.bar.dual) (hermitian A) = Signed.ident A.pt :=
  Signed.twist_invol A.pt

theorem dagger_formula (f : sys.Hom A B) :
    (dualHom (barMap f)).transport
      (Signed.pair (Signed.inv (hermitian B)) (Signed.inv (hermitian A))) = f.dag := by
  have h : dualHom (barMap f) = f.dag :=
    (dag_conjugateBordism A.normalSign B.normalSign (barMap f)).symm.trans (congrArg IntervalDiagram.dag
      (barMap_twice f))
  rw [h]
  change f.dag.transport (Signed.pair (Signed.inv (Signed.twist B.pt))
    (Signed.inv (Signed.twist A.pt))) = _
  have hi (X : Type) : Signed.inv (Signed.twist X) = Signed.twist X := by
    apply Signed.ext
    · rfl
    · funext i
      change (-1 : ℤˣ)⁻¹ = -1
      simp
  rw [hi, hi, ← Signed.twist_pair, transport_twist_cancel]

theorem ket_formula (f : sys.Hom A B) :
    source.ketBordism A B f =
      (dualizeInput A.bar.dual B (f.transport (Signed.pair (hermitian A) (Signed.ident B.pt)))).transport
        (Signed.pair (Signed.ident Empty)
          (Signed.pair (Signed.ident B.pt) (Signed.inv (eta A.bar)))) := by
  change IntervalBordism A.pt B.pt at f
  change f.transport (ketPermutation A.normalSign B.pt) = ((f.transport _).transport _).transport _
  dsimp only [SignedPoints.empty, SignedPoints.sum, SignedPoints.dual, SignedPoints.bar, ops, sys, eta,
    hermitian] at *
  simp only [← transport_comp]
  apply congrArg (fun s => f.transport s)
  apply Signed.ext
  · apply Equiv.ext
    rintro (x | x) <;> rfl
  · funext x
    cases x <;> simp [Signed.comp, Signed.pair, Signed.inv, Signed.ident, ketPermutation, Signed.twist]

/-- A pure change of endpoint signs commutes with conjugation of the cylinder. -/
theorem bar_sign (A : SignedPoints) (v : A.pt → ℤˣ) :
    conjData.conj (ops.post (A := A) (B := A) (C := A) ⟨Equiv.refl _, v⟩ (IntervalDiagram.ident A.pt)) =
      ops.post (A := A.bar) (B := A.bar) (C := A.bar) ⟨Equiv.refl _, v⟩
        (IntervalDiagram.ident A.pt) := by
  let u : Signed A.pt A.pt := ⟨Equiv.refl _, v⟩
  let t := dualPermutation (frame A) (frame A)
  have he : Signed.comp t (Signed.pair (Signed.ident A.pt) u) =
      Signed.comp (Signed.pair u (Signed.ident A.pt)) t := by
    apply Signed.ext
    · apply Equiv.ext
      rintro (x | x) <;> rfl
    · funext x
      cases x <;> simp [Signed.comp, Signed.pair, Signed.ident, t, u, dualPermutation, mul_comm]
  change (((IntervalDiagram.ident A.pt).transport (Signed.pair (Signed.ident A.pt) u)).transport t).dag =
    IntervalDiagram.post u (IntervalDiagram.ident A.pt)
  rw [← transport_comp, he, transport_comp, dag_transport]
  change (conjugateBordism (frame A) (frame A) (IntervalDiagram.ident A.pt)).transport _ = _
  rw [conjugateBordism_ident]
  rfl


/-- Conjugation and duality commute on signed points.
Here the comparison is first typed in the original frame. -/
def appendixCommute (A : SignedPoints) : ops.Iso A.dual.bar A.bar.dual := Signed.ident A.pt

/-- For the original conjugation, ρ_{Ā^∨} ∘ ρ_A is the twist on the points of A. This is the comparison to transport
when one changes the convention for conjugation. -/
theorem appendix_spin (A : SignedPoints) :
    system.hermitianStructure.doubleRho appendixCommute A =
      ops.comp (system.hermitianStructure.inverseDualCompRho A) (ops.twist A) := by
  apply Signed.ext
  · rfl
  · funext i
    change (1 : ℤˣ)⁻¹ * ((-1 * A.normalSign i * (-1 * A.normalSign i) * 1) * (-1 * A.gaugeSign i * A.gaugeSign
      i)) = 1 * -1
    simp [Int.units_mul_self]

/-- The Appendix A data with the nontrivial double comparison exposed. -/
def appendixSystem : Bordisms.ConjugationConvention geometry := system.coherent appendixCommute appendix_spin

theorem appendix_double (A : SignedPoints) :
    appendixSystem.hermitianStructure.doubleConjugation A = ops.double A :=
  (appendixSystem.double A).symm

/-- Conjugating an arbitrary boundary isomorphism in normal coordinates.
In particular permutations and the signs of lifted point maps are retained. -/
def barLabel {A B : SignedPoints} (f : ops.Iso A B) : ops.Iso A.bar B.bar :=
  SignedPoints.flipDual (A := A) (B := B) f

/-- The component of the change of frame is natural for all signed
boundary isomorphisms, including those changing both flags. -/
theorem changeFrame_natural (f : ops.Iso A B) :
    ops.comp (barLabel f) (changeFrame A) =
      ops.comp (changeFrame B) (SignedPoints.flipBar (A := A) (B := B) f) := by
  apply Signed.ext
  · rfl
  · funext i
    change A.normalSign i * B.normalSign (f.pointEquiv i) * f.weight i * -A.gaugeSign i =
      -B.gaugeSign (f.pointEquiv i) * (A.gaugeSign i * B.gaugeSign (f.pointEquiv i) * (A.normalSign i *
        B.normalSign (f.pointEquiv i) * f.weight i))
    have he (a b c : ℤˣ) : c * -a = -b * (a * b * c) := by
      rw [← mul_assoc (-b),neg_mul,mul_left_comm b a,Int.units_mul_self,mul_one,mul_comm]
    exact he _ _ _

theorem conjugate_changeFrame (A : SignedPoints) :
    SignedPoints.flipBar (A := A.bar) (B := A.bar) (changeFrame A) =
      (show ops.Iso A.bar.bar A.bar.bar from changeFrame A) := by
  exact SignedPoints.flipBar_of_flags A.bar A.bar _ (fun _ => rfl) (fun _ => rfl)

/-- The coherence square for a change of involution. In the new frame
the comparison is literally the equality map of the boundary records. -/
theorem transport_double (A : SignedPoints) :
    ops.comp (changeFrame A.bar)
      (ops.comp (SignedPoints.flipBar (A := A.bar) (B := A.bar) (changeFrame A))
        (appendixSystem.hermitianStructure.doubleConjugation A)) = eqIso (SignedPoints.bar_bar A).symm := by
  rw [conjugate_changeFrame,appendix_double,changeFrame_twice,doubleConjugation_eq]

/-- The transformed conjugation of ρ carries one compensating twist.
The inverse-dual equation is `hermitian_dual` above. -/
theorem conjugate_hermitian (A : SignedPoints) :
    barLabel (hermitian A) = ops.comp (hermitian A.bar) (ops.twist A.bar) := by
  apply Signed.ext
  · rfl
  · funext i
    change A.normalSign i * (-1 * A.normalSign i) * -1 = -1 * -1
    simp [Int.units_mul_self]


/-- The positive-cylinder condition used to transport an antiunitary.
Here conjugation of an endpoint sign preserves its value. -/
theorem frame_cylinder (A : SignedPoints) :
    Bordisms.ConjugationConvention.ConjugateOnCylinders (changeFrame A)
      (SignedPoints.flipBar (A := A.bar) (B := A.bar) (changeFrame A)) := by
  intro t _
  rw [conjugate_changeFrame]
  change conjData.conj (ops.post (changeFrame A) (cylinders.cyl A.bar t)) =
    ops.post (show ops.Iso A.bar.bar A.bar.bar from changeFrame A) (cylinders.cyl A.bar.bar t)
  rw [cyl_eq,cyl_eq]
  exact bar_sign A.bar (fun i => -A.gaugeSign i)

variable {partitionFunction : PartitionFunction sys.reflection} (𝒵 : FunctorialQFT.{h} ops partitionFunction)

/-- The change acts on the outgoing conjugate state. -/
def 𝒯 (A : SignedPoints) : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace A.bar :=
  appendixSystem.transported 𝒵 changeFrame A

theorem 𝒯_natural (f : sys.Hom A B) (x : 𝒵.evolution.stateSpace A) :
    𝒵.evolution.op (barMap f) (𝒯 𝒵 A x) = 𝒯 𝒵 B (𝒵.evolution.op f x) := by
  erw [barMap_compare]
  exact appendixSystem.transported_natural 𝒵 changeFrame f x

/-- The square is the identity under the equality A = Ā̄.
The proof uses the coherence square, with no restriction on parity. -/
theorem 𝒯_twice (A : SignedPoints) (x : 𝒵.evolution.stateSpace A) :
    𝒯 𝒵 A.bar (𝒯 𝒵 A x) = ((SignedPoints.bar_bar A).symm ▸ x : 𝒵.evolution.stateSpace A.bar.bar) :=
  appendixSystem.transported_strict 𝒵 changeFrame
    (fun W => SignedPoints.flipBar (A := W.bar) (B := W.bar) (changeFrame W))
    frame_cylinder (fun W => (SignedPoints.bar_bar W).symm) transport_double A x

/-- Here 𝓡 : Ā → A is the identity on points and has all signs +1.
This particular isomorphism satisfies 𝓡 ∘ 𝓡̄ = 1. The Pin⁺ lift
in footnote 27 instead satisfies 𝓡 ∘ 𝓡̄ = θ_A. -/
def 𝓡 (A : SignedPoints) : ops.Iso A.bar A := Signed.ident A.pt

theorem barMap_reflection (A : SignedPoints) :
    barMap (A := A.bar) (B := A) (ops.post (𝓡 A) (IntervalDiagram.ident A.pt)) =
      ops.post (A := A.bar.bar) (𝓡 A.bar) (IntervalDiagram.ident A.pt) := by
  change conjugateBordism A.normalSign A.normalSign (IntervalDiagram.post (Signed.ident A.pt)
    (IntervalDiagram.ident A.pt)) =
    IntervalDiagram.post (Signed.ident A.pt) (IntervalDiagram.ident A.pt)
  rw [post_ident, conjugateBordism_ident]

/-- In this example `𝓡` is the identity on points, so
the composite in footnote 27 is the time-reversal symmetry 𝖳̂. -/
def timeReversal (A : SignedPoints) : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace A :=
  (𝒯 𝒵 A).trans (𝒵.map (𝓡 A))

/-- For the 𝓡 of this signed interval example, (𝓡̂ 𝒯̂)² = 1.
In the geometric Pin⁺ case of footnote 27 the square is (−1)^F̂. -/
theorem timeReversal_twice (A : SignedPoints) (x : 𝒵.evolution.stateSpace A) :
    timeReversal 𝒵 A (timeReversal 𝒵 A x) = x := by
  have h := 𝒯_natural 𝒵 (A := A.bar) (B := A)
    (ops.post (𝓡 A) (IntervalDiagram.ident A.pt)) (𝒯 𝒵 A x)
  erw [barMap_reflection, 𝒵.post, 𝒵.post,
    𝒵.constantCylinder_apply A.bar (IntervalDiagram.ident A.pt) (fun t _ => cyl_eq A.bar t),
    𝒵.constantCylinder_apply A.bar.bar (IntervalDiagram.ident A.pt) (fun t _ => cyl_eq A.bar.bar t)] at h
  change 𝒵.map (𝓡 A) (𝒯 𝒵 A (𝒵.map (𝓡 A) (𝒯 𝒵 A x))) = _
  have e : ops.comp (𝓡 A) (ops.comp (𝓡 A.bar) (doubleConjugation A)) = ops.ident A :=
    (Signed.ident_comp _).trans (Signed.ident_comp _)
  have hk (y : 𝒵.evolution.stateSpace A) : 𝒵.map (doubleConjugation A) y = ((SignedPoints.bar_bar A).symm ▸ y :
    𝒵.evolution.stateSpace A.bar.bar) := by
    rw [doubleConjugation_eq]
    exact Bordisms.ConjugationConvention.map_equality 𝒵 _ y
  erw [← h, 𝒯_twice, ← hk, ← 𝒵.comp (𝓡 A.bar), ← 𝒵.comp, e, 𝒵.ident]

/-- A QFT with 𝒯̂ natural for all signed intervals and 𝒯̂_{Ā} 𝒯̂_A = 1. -/
theorem existence :
    ∃ (𝒵 : FunctorialQFT.{1} ops partition)
      (T : ∀ A, 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace A.bar),
      (∀ {A B} (f : sys.Hom A B) (x : 𝒵.evolution.stateSpace A),
        𝒵.evolution.op (barMap f) (T A x) = T B (𝒵.evolution.op f x)) ∧
      ∀ A (x : 𝒵.evolution.stateSpace A), T A.bar (T A x) = ((SignedPoints.bar_bar A).symm ▸ x :
        𝒵.evolution.stateSpace A.bar.bar) := by
  obtain ⟨M⟩ := system.diagrams.existence partition
  exact ⟨M, 𝒯 M, fun f x => 𝒯_natural M f x, 𝒯_twice M⟩

end Wormholes.PinPair.IntervalModel.NormalConjugation
