module

public import Wormholes.SourceJoinShrink
public import Wormholes.SourceJoinTransition

/-!
# Gluing open neighborhoods of a nonempty compact intersection

Restrict the transition so that its graph is closed near the two compact subsets, then use these neighborhoods in the two-chart construction.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {S X Y : Spacetime.{u} smoothModel}

theorem openJoin_exists [LocallyCompactSpace ModelSpace] (p : S ⟶ X) (q : S ⟶ Y)
    {D : Set S.space} {K : Set X.space} {L : Set Y.space}
    (hD : IsCompact D) (hK : IsCompact K) (hL : IsCompact L) (hne : D.Nonempty)
    (hp : Function.Injective p.toFun) (hq : Function.Injective q.toFun)
    (pk : Set.MapsTo p.toFun D K) (ql : Set.MapsTo q.toFun D L)
    (hm : ∀ z, p z ∈ K → q z ∈ L → z ∈ D) : Nonempty (OpenJoin p q D K L) := by
  obtain ⟨e,U,V,fwd,rev,hsrc,hd,he,hu,hv,ku,lv,hg⟩ :=
    shrink_transition p q hD hK hL hne hp hq hm
  exact join_of_transition p q e fwd rev pk ql hne hsrc hd he hu hv ku lv hg

end Wormholes.Spatial.Germ.Spacetime
