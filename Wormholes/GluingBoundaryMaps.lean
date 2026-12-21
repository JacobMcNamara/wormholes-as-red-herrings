module

public import Wormholes.BordismGluingDiagrams

/-!
# Comparing the boundary maps in two gluings

`asOutgoing` takes the maps at the incoming and outgoing components
of a bordism A ⟶ B and views them as maps on B ⊔ A^∨. For a
diagram r, `Sends r p a b P` says that the equations on the paired
components hold exactly when P does, and the resulting maps are b.
This lets us prove that different orders of gluing agree.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace BoundaryTest

variable (p : BoundaryTest hermitianData)

def asOutgoing (a : p.Maps A) (b : p.Maps B) : p.Maps (B.sum (hermitianData.dual A)) :=
  join p.componentFunctor b (p.forgetArrowOfTime.incoming a)

theorem cases_pair {P : p.Maps (A.sum B) → Prop}
    (c : p.Maps (A.sum B)) (h : ∀ a b, P (join p.componentFunctor a b)) : P c :=
  (join_split p.componentFunctor c) ▸ h _ _

theorem cases_asOutgoing {P : p.Maps (B.sum (hermitianData.dual A)) → Prop}
    (c : p.Maps (B.sum (hermitianData.dual A))) (h : ∀ a b, P (p.asOutgoing a b)) : P c := by
  have he : p.asOutgoing (p.forgetArrowOfTime.outgoing (A := A) (right p.componentFunctor c))
    (left p.componentFunctor c) = c := by
    rw [asOutgoing, p.forgetArrowOfTime.in_out, join_split]
  exact he ▸ h _ _

theorem empty_eq (a : p.Maps (Boundary.empty.{w} Component)) : a = nil p.componentFunctor p.target := by
  funext i
  exact PEmpty.elim i

end BoundaryTest

namespace GluingDiagram

variable {p : BoundaryTest hermitianData} {a : p.Maps A} {b : p.Maps B} {x : p.Maps X} {y : p.Maps Y}
  {diagram₁ : GluingDiagram hermitianData A B} {diagram₂ : GluingDiagram hermitianData B X} {diagram₃ :
    GluingDiagram hermitianData X Y} {P Q : Prop}

def Sends (diagram₁ : GluingDiagram hermitianData A B) (p : BoundaryTest hermitianData) (a : p.Maps A)
    (b : p.Maps B) (P : Prop) : Prop :=
  ∀ z, diagram₁.rel p a z ↔ P ∧ z = b

theorem Sends.iff (h : diagram₁.Sends p a b P) (e : P ↔ Q) : diagram₁.Sends p a b Q :=
  fun z => (h z).trans (and_congr e Iff.rfl)

theorem Sends.comp (h : diagram₁.Sends p a b P) (k : diagram₂.Sends p b x Q) :
    (diagram₁.seq diagram₂).Sends p a x (P ∧ Q) := by
  intro z
  change (∃ b', diagram₁.rel p a b' ∧ diagram₂.rel p b' z) ↔ _
  constructor
  · rintro ⟨b',h',k'⟩
    obtain ⟨hp,rfl⟩ := (h b').mp h'
    exact ⟨⟨hp,((k z).mp k').1⟩, ((k z).mp k').2⟩
  · rintro ⟨⟨hp,hq⟩,rfl⟩
    exact ⟨b, (h b).mpr ⟨hp,rfl⟩, (k _).mpr ⟨hq,rfl⟩⟩

theorem Sends.tensor (h : diagram₁.Sends p a b P) (k : diagram₃.Sends p x y Q) :
    (diagram₁.tensor diagram₃).Sends p (join p.componentFunctor a x) (join p.componentFunctor b y) (P ∧ Q) := by
  intro z
  induction z using p.cases_pair with
  | h i j =>
    change diagram₁.rel p a i ∧ diagram₃.rel p x j ↔ _
    rw [h, k, join_eq]
    exact and_and_and_comm

theorem sends_reindex (f : A ⟶ B) (h : pull p.componentFunctor f b = a) :
    (reindex hermitianData f).Sends p a b True := by
  intro z
  change pull p.componentFunctor f z = a ↔ _
  rw [← h, (pull_injective p.componentFunctor f).eq_iff, true_and]

theorem sends_id (p : BoundaryTest hermitianData) (a : p.Maps A) :
    (reindex hermitianData (𝟙 A)).Sends p a a True := sends_reindex _ (pull_id p.componentFunctor a)

theorem sends_identifyPair (p : BoundaryTest hermitianData) (a b : p.Maps A) :
    (identifyPair hermitianData A).Sends p (p.asOutgoing a b) (nil p.componentFunctor p.target) (b = a) := by
  intro z
  change p.forgetArrowOfTime.incoming b = p.forgetArrowOfTime.incoming a ↔ _
  rw [p.forgetArrowOfTime.incoming_inj.eq_iff, p.empty_eq z, eq_self, and_true]

theorem ext_sends (diagram₁ diagram₂ : GluingDiagram hermitianData A B)
    (h : ∀ (p : BoundaryTest hermitianData) (a : p.Maps A), ∃ (b : p.Maps B) (P : Prop),
      diagram₁.Sends p a b P ∧ diagram₂.Sends p a b P) : diagram₁ = diagram₂ := by
  ext p a b
  obtain ⟨_,_,hr,hs⟩ := h p a
  exact (hr b).trans (hs b).symm

end GluingDiagram

end Wormholes.Spatial.Germ.Outward
