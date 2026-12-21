module

public import Wormholes.BoundaryGeometry

/-!
# Supertrace (3.27) and ordinary trace (3.28)

Direct gluing gives str_Bord N. Inserting the twist θ_B first
gives tr_Bord N. As θ_B² = id_B, the converse formula holds too.

For f,g : B ⟶ B, exchanging the two inputs of f ⊔ g before direct
gluing gives the super-trace of the composite. The corresponding
formula for the ordinary trace includes a twist on one component.
This is the exchange used in Figure 18.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

/-- The super-trace `str` and its relation to the ordinary trace. -/
structure Supertrace (boundaryOps : BoundaryOps kets) where
  str : ∀ {A}, bordisms.Hom A A → Closed
  trace_eq_supertrace_twist : ∀ {A} (f : bordisms.Hom A A), bordisms.bordismTrace f = str (boundaryOps.post
    (boundaryOps.twist A) f)

namespace Supertrace

variable (supertrace : boundaryOps.Supertrace) (boundaryGeometry : boundaryOps.BoundaryGeometry)

/-- Gluing opposite pairs of boundary components of f ⊔ g gives
the super-trace of f ∘ g. -/
def CrossJoining : Prop :=
  ∀ A (f g : bordisms.Hom A A),
    supertrace.str (boundaryOps.pre (boundaryOps.swap A A) (disjointUnion.pair f g)) = supertrace.str
      (bordisms.comp f g)

include boundaryGeometry

/-- Since θ_A² = 1, str_Bord(f) = tr_Bord(θ_A ∘ f). -/
theorem supertrace_eq_trace_twist {A : Obj} (f : bordisms.Hom A A) :
    supertrace.str f = bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist A) f) := by
  have h := supertrace.trace_eq_supertrace_twist (boundaryOps.post (boundaryOps.twist A) f)
  rw [boundaryGeometry.swapCoherence.invol] at h
  exact h.symm

/-- Cyclicity of the ordinary trace and naturality of the twist
give cyclicity of the super-trace. -/
theorem cyclic {A B : Obj} (f : bordisms.Hom A B) (g : bordisms.Hom B A) :
    supertrace.str (bordisms.comp g f) = supertrace.str (bordisms.comp f g) := by
  rw [supertrace.supertrace_eq_trace_twist boundaryGeometry, supertrace.supertrace_eq_trace_twist
    boundaryGeometry, boundaryGeometry.twistLaws.natural,
    bordisms.cyclic, boundaryGeometry.action.post_comp]

/-- Using the same boundary isomorphism at both ends preserves
the super-trace. Cut off a short cylinder to apply cyclicity. -/
theorem relabel {A B : Obj} (u : boundaryOps.Iso A B) (f : bordisms.Hom A A) :
    supertrace.str (boundaryOps.post u (boundaryOps.pre u f)) = supertrace.str f := by
  obtain ⟨r, _, g, rfl⟩ := cylinders.cut f
  rw [← boundaryGeometry.action.comp_pre, ← boundaryGeometry.action.post_comp,
    supertrace.cyclic boundaryGeometry,
    boundaryGeometry.action.comp_relabel, supertrace.cyclic boundaryGeometry]

/-- The opposite convention for the order of the joined arrows gives
exactly the same primitive cross-joining condition. -/
theorem crossJoining_iff_reverse : supertrace.CrossJoining ↔
    ∀ A (f g : bordisms.Hom A A),
      supertrace.str (boundaryOps.pre (boundaryOps.swap A A) (disjointUnion.pair f g)) = supertrace.str
        (bordisms.comp g f) := by
  constructor
  · intro h A f g
    exact (h A f g).trans (supertrace.cyclic boundaryGeometry g f)
  · intro h A f g
    exact (h A f g).trans (supertrace.cyclic boundaryGeometry f g)

end Supertrace

namespace BoundaryGeometry

variable (boundaryGeometry : boundaryOps.BoundaryGeometry)

include boundaryGeometry

/-- The output twist cancels the input twist on the second strand, leaving
one twist on the first strand of an ordinary cross-joining. -/
theorem twist_pre_twistedSwap (A : Obj) (f g : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.twist (disjointUnion.obj A A)) (boundaryOps.pre (boundaryOps.twistedSwap A A)
      (disjointUnion.pair f g)) =
      boundaryOps.pre (boundaryOps.swap A A) (disjointUnion.pair (boundaryOps.post (boundaryOps.twist A) f)
        g) := by
  rw [twistedSwap, boundaryGeometry.action.pre_comp, boundaryGeometry.action.pre_pair,
    boundaryGeometry.action.pre_ident,
    boundaryGeometry.action.post_pre, boundaryGeometry.twist_pair, boundaryGeometry.action.pair,
      boundaryGeometry.twist]

/-- Deduce the identity for the ordinary trace from the super-trace
identity by inserting the twist as in (3.28). -/
theorem traceLaw_of_supertrace (supertrace : boundaryOps.Supertrace) (h : supertrace.CrossJoining) :
    boundaryOps.TraceSwap := by
  intro A f g
  calc
    bordisms.bordismTrace (boundaryOps.pre (boundaryOps.twistedSwap A A) (disjointUnion.pair f g)) =
        supertrace.str (boundaryOps.post (boundaryOps.twist (disjointUnion.obj A A))
          (boundaryOps.pre (boundaryOps.twistedSwap A A) (disjointUnion.pair f g))) :=
            supertrace.trace_eq_supertrace_twist _
    _ = supertrace.str (boundaryOps.pre (boundaryOps.swap A A) (disjointUnion.pair (boundaryOps.post
      (boundaryOps.twist A) f) g)) :=
      congrArg supertrace.str (boundaryGeometry.twist_pre_twistedSwap A f g)
    _ = supertrace.str (bordisms.comp (boundaryOps.post (boundaryOps.twist A) f) g) := h A _ _
    _ = supertrace.str (boundaryOps.post (boundaryOps.twist A) (bordisms.comp f g)) :=
      congrArg supertrace.str (boundaryGeometry.action.post_comp (boundaryOps.twist A) f g)
    _ = bordisms.bordismTrace (bordisms.comp f g) := (supertrace.trace_eq_supertrace_twist _).symm

/-- The defining equation (3.28) and the formula for the super-trace
of the composite suffice. -/
theorem traceLaw_of_str (str : ∀ {A}, bordisms.Hom A A → Closed)
    (trace_eq_supertrace_twist : ∀ {A} (f : bordisms.Hom A A), bordisms.bordismTrace f =
      str (boundaryOps.post (boundaryOps.twist A) f))
    (cross : ∀ A (f g : bordisms.Hom A A),
      str (boundaryOps.pre (boundaryOps.swap A A) (disjointUnion.pair f g)) = str (bordisms.comp f g)) :
        boundaryOps.TraceSwap :=
  boundaryGeometry.traceLaw_of_supertrace ⟨str, trace_eq_supertrace_twist⟩ cross

/-- The reversed composite ordering in the gluing identity for bordisms is also sufficient. -/
theorem traceLaw_of_str_reverse (str : ∀ {A}, bordisms.Hom A A → Closed)
    (trace_eq_supertrace_twist : ∀ {A} (f : bordisms.Hom A A), bordisms.bordismTrace f =
      str (boundaryOps.post (boundaryOps.twist A) f))
    (cross : ∀ A (f g : bordisms.Hom A A),
      str (boundaryOps.pre (boundaryOps.swap A A) (disjointUnion.pair f g)) = str (bordisms.comp g f)) :
        boundaryOps.TraceSwap := by
  let supertrace : boundaryOps.Supertrace := ⟨str, trace_eq_supertrace_twist⟩
  exact boundaryGeometry.traceLaw_of_supertrace supertrace ((supertrace.crossJoining_iff_reverse
    boundaryGeometry).mpr cross)

end BoundaryGeometry
end Wormholes.TracePairingData.BoundaryOps
