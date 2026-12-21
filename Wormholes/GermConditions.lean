module

public import Wormholes.GermSides
public import Wormholes.GermSmooth

/-!
# Smoothness and coorientation descend to germs
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter CategoryTheory
open scoped Topology

universe u v w r i

variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type r}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  {S : Set X} {T : Set Y} {U : Set Z} {V : Set W}

namespace Arrow

variable {s : Sides S} {t : Sides T} {u : Sides U} {f : Arrow S T} {g : Arrow T U}

def Carries (f : Arrow S T) (s : Sides S) (t : Sides T) : Prop :=
  ∃ p : Map S T, mk p = f ∧ p.Carries s t

@[simp] theorem mk_carries {p : Map S T} : (mk p).Carries s t ↔ p.Carries s t := by
  constructor
  · rintro ⟨q,h,hq⟩
    exact hq.congr (mk_eq.mp h)
  · exact fun hp => ⟨p,rfl,hp⟩

theorem carries_refl (s : Sides S) : (refl S).Carries s s := mk_carries.mpr (Map.carries_refl s)

theorem Carries.symm (h : f.Carries s t) : f.symm.Carries t s := by
  obtain ⟨p,rfl,hp⟩ := h
  exact mk_carries.mpr hp.symm

theorem Carries.trans (h : f.Carries s t) (k : g.Carries t u) : (f.trans g).Carries s u := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := k
  exact mk_carries.mpr (hp.trans hq)

theorem Carries.reverse (h : f.Carries s t) : f.Carries s.reverse t.reverse := by
  obtain ⟨p,rfl,hp⟩ := h
  exact mk_carries.mpr hp.reverse

variable {VectorSpace F G ModelSpace H' H'' : Type*}
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace ModelSpace] [TopologicalSpace H'] [TopologicalSpace H'']
  [ChartedSpace ModelSpace X] [ChartedSpace H' Y] [ChartedSpace H'' Z]
  (smoothModel₁ : ModelWithCorners ℝ VectorSpace ModelSpace) (smoothModel₂ : ModelWithCorners ℝ F H')
  (smoothModel₃ : ModelWithCorners ℝ G H'')

def Smooth (f : Arrow S T) : Prop := ∃ p : Map S T, mk p = f ∧ Map.Smooth smoothModel₁ smoothModel₂ p

variable {smoothModel₁ smoothModel₂ smoothModel₃}

@[simp] theorem mk_smooth {p : Map S T} : Smooth smoothModel₁ smoothModel₂ (mk p) ↔ Map.Smooth smoothModel₁ smoothModel₂ p := by
  constructor
  · rintro ⟨q,h,hq⟩
    exact hq.congr (mk_eq.mp h)
  · exact fun hp => ⟨p,rfl,hp⟩

theorem smooth_refl (smoothModel₁ : ModelWithCorners ℝ VectorSpace ModelSpace) (S : Set X) :
    Smooth smoothModel₁ smoothModel₁ (refl S) := mk_smooth.mpr (Map.smooth_refl smoothModel₁ S)

theorem Smooth.symm (h : Smooth smoothModel₁ smoothModel₂ f) : Smooth smoothModel₂ smoothModel₁ f.symm := by
  obtain ⟨p,rfl,hp⟩ := h
  exact mk_smooth.mpr hp.symm

theorem Smooth.trans (h : Smooth smoothModel₁ smoothModel₂ f) (k : Smooth smoothModel₂ smoothModel₃ g) :
    Smooth smoothModel₁ smoothModel₃ (f.trans g) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := k
  exact mk_smooth.mpr (hp.trans hq)

end Arrow

end Wormholes.Spatial.Germ
