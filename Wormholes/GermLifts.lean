module

public import Wormholes.GermLiftUnique

/-!
# Lifts of ambient germs through projections of pairs

A lifting square is imposed in neighborhoods of the entire specified subset.
The projections themselves need only be continuous there.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

variable {X Y Z A B C : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {S : Set X} {T : Set Y} {U : Set Z} {D : Set A} {E : Set B} {H : Set C}

structure Projection (D : Set A) (S : Set X) where
  proj : A → X
  maps : Set.MapsTo proj D S
  cont : ∀ x ∈ D, ContinuousAt proj x

namespace Projection

def comp (p : Projection D S) (q : Projection S T) : Projection D T where
  proj := q.proj ∘ p.proj
  maps := q.maps.comp p.maps
  cont x hx := (q.cont _ (p.maps hx)).comp (p.cont x hx)

end Projection

namespace Arrow

def Lifts (f : Arrow D E) (p : Projection D S) (q : Projection E T) (k : Arrow S T) : Prop :=
  ∃ F K, mk F = f ∧ mk K = k ∧ ∀ x ∈ D, (q.proj ∘ F.partialHomeomorph) =ᶠ[𝓝 x] (K.partialHomeomorph ∘ p.proj)

variable {p : Projection D S} {q : Projection E T} {r : Projection H U}
  {f : Arrow D E} {g : Arrow E H} {k : Arrow S T} {l : Arrow T U}

theorem mk_lifts_iff (F : Map D E) (K : Map S T) :
    (mk F).Lifts p q (mk K) ↔ ∀ x ∈ D, (q.proj ∘ F.partialHomeomorph) =ᶠ[𝓝 x]
      (K.partialHomeomorph ∘ p.proj) := by
  constructor
  · rintro ⟨F', K', hF, hK, h⟩ x hx
    filter_upwards [mk_eq.mp hF x hx, h x hx,
      (p.cont x hx).tendsto.eventually (mk_eq.mp hK _ (p.maps hx))] with y hy he hy'
    exact (congrArg q.proj hy.symm).trans (he.trans hy')
  · exact fun h => ⟨F, K, rfl, rfl, h⟩

theorem lifts_refl (p : Projection D S) : (refl D).Lifts p p (refl S) :=
  ⟨Map.refl D, Map.refl S, rfl, rfl, fun _ _ => EventuallyEq.rfl⟩

theorem Lifts.trans (hf : f.Lifts p q k) (hg : g.Lifts q r l) :
    (f.trans g).Lifts p r (k.trans l) := by
  obtain ⟨F, K, rfl, rfl, h⟩ := hf
  obtain ⟨otherMap, L, rfl, rfl, h'⟩ := hg
  refine ⟨F.trans otherMap, K.trans L, rfl, rfl, fun x hx => ?_⟩
  filter_upwards [h x hx, (F.partialHomeomorph.continuousAt (F.source hx)).tendsto.eventually
    (h' _ (F.maps hx))] with y hy hy'
  exact hy'.trans (congrArg L.partialHomeomorph hy)

theorem Lifts.symm (hf : f.Lifts p q k) : f.symm.Lifts q p k.symm := by
  obtain ⟨F, K, rfl, rfl, h⟩ := hf
  refine ⟨F.symm, K.symm, rfl, rfl, fun y hy => ?_⟩
  have hc := (F.partialHomeomorph.continuousAt_symm (F.target hy)).tendsto
  have hx := F.back hy
  filter_upwards [hc.eventually (h _ hx), F.partialHomeomorph.eventually_right_inverse (F.target hy),
    hc.eventually ((p.cont _ hx).tendsto.eventually
      (K.partialHomeomorph.eventually_left_inverse (K.source (p.maps hx))))] with z he hr hl
  change q.proj (F.partialHomeomorph (F.partialHomeomorph.symm z)) = K.partialHomeomorph (p.proj
    (F.partialHomeomorph.symm z)) at he
  rw [hr] at he
  exact hl.symm.trans (congrArg K.partialHomeomorph.symm he.symm)

theorem Lifts.overEq {g' : Arrow D E} (hf : f.Lifts p q k) (hg : g'.Lifts p q k) :
    f.OverEq g' q.proj := by
  obtain ⟨F, K, rfl, rfl, h⟩ := hf
  obtain ⟨otherMap, rfl⟩ := g'.exists_map
  exact (mk_overEq_iff F otherMap q.proj).mpr fun x hx =>
    (h x hx).trans (((mk_lifts_iff otherMap K).mp hg x hx).symm)

theorem Lifts.compose_projection {S' : Set Z} {T' : Set C}
    {p' : Projection S S'} {q' : Projection T T'} {b : Arrow S' T'}
    (hf : f.Lifts p q k) (hk : k.Lifts p' q' b) :
    f.Lifts (p.comp p') (q.comp q') b := by
  obtain ⟨F, K, rfl, rfl, h⟩ := hf
  obtain ⟨otherMap, rfl⟩ := b.exists_map
  refine ⟨F, otherMap, rfl, rfl, fun x hx => ?_⟩
  filter_upwards [h x hx, (p.cont x hx).tendsto.eventually
    ((mk_lifts_iff K otherMap).mp hk _ (p.maps hx))] with y hy hy'
  exact (congrArg q'.proj hy).trans hy'

end Arrow

end Wormholes.Spatial.Germ
