module

public import Wormholes.BoundaryOps

/-!
# The bordism group of spatial manifolds (3.34)

Take the quotient by the relation that a bordism A → B exists.
Disjoint union gives addition. The ket bordism of a cylinder,
∅ → A ⊔ Ā, witnesses [Ā] = −[A].
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {A B : Obj}

/-- Direct connectivity suffices since bordisms can be sewn. -/
def bordismSetoid (cylinders : bordisms.CylinderSemigroup) : Setoid Obj where
  r A B := Nonempty (bordisms.Hom A B)
  iseqv := ⟨fun A => ⟨cylinders.cyl A 1⟩, fun ⟨f⟩ => ⟨bordisms.dag f⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨bordisms.comp g f⟩⟩

namespace BoundaryOps

variable (boundaryOps : BoundaryOps kets)

/-- The structural isomorphisms of the boundary supply the group laws. -/
def BordismGroup (_P : BoundaryOps kets) := Quotient (bordismSetoid cylinders)

def bordismClass (A : Obj) : boundaryOps.BordismGroup := Quotient.mk (bordismSetoid cylinders) A

theorem bordismClass_eq_iff : boundaryOps.bordismClass A = boundaryOps.bordismClass B ↔
    Nonempty (bordisms.Hom A B) :=
  Quotient.eq

theorem bordismClass_eq (f : bordisms.Hom A B) : boundaryOps.bordismClass A = boundaryOps.bordismClass B :=
  boundaryOps.bordismClass_eq_iff.mpr ⟨f⟩

theorem bordismClass_iso (e : boundaryOps.Iso A B) : boundaryOps.bordismClass A = boundaryOps.bordismClass B :=
  boundaryOps.bordismClass_eq (boundaryOps.post e (cylinders.cyl A 1))

theorem bordismClass_surjective : Function.Surjective boundaryOps.bordismClass :=
  fun x => Quotient.exists_rep x

instance : Zero boundaryOps.BordismGroup := ⟨boundaryOps.bordismClass spatial.empty⟩

instance : Add boundaryOps.BordismGroup :=
  ⟨Quotient.map₂ disjointUnion.obj (fun _ _ ⟨f⟩ _ _ ⟨g⟩ => ⟨disjointUnion.pair f g⟩)⟩

/-- Given f ∶ A → B, use |f†⟩_Bord, the symmetry and the identification
of A with Ā̄ to obtain a bordism Ā → B̄. Its existence is enough
for conjugation to descend to the quotient. -/
def conjugateWitness (f : bordisms.Hom A B) : bordisms.Hom (kets.bar A) (kets.bar B) :=
  (kets.ketBordism (kets.bar A) (kets.bar B)).symm
    (boundaryOps.post (boundaryOps.pair (boundaryOps.ident _) (boundaryOps.double A))
      (boundaryOps.post (boundaryOps.swap A (kets.bar B)) (kets.ketBordism B A (bordisms.dag f))))

instance : Neg boundaryOps.BordismGroup :=
  ⟨Quotient.map kets.bar (fun _ _ ⟨f⟩ => ⟨boundaryOps.conjugateWitness f⟩)⟩

@[simp] theorem bordismClass_empty : boundaryOps.bordismClass spatial.empty = 0 := rfl

@[simp] theorem bordismClass_pair (A B : Obj) :
    boundaryOps.bordismClass (disjointUnion.obj A B) = boundaryOps.bordismClass A +
      boundaryOps.bordismClass B := rfl

@[simp] theorem bordismClass_bar (A : Obj) :
    boundaryOps.bordismClass (kets.bar A) = -boundaryOps.bordismClass A := rfl

instance : AddCommGroup boundaryOps.BordismGroup where
  add_assoc x y z := by
    obtain ⟨A, rfl⟩ := boundaryOps.bordismClass_surjective x
    obtain ⟨B, rfl⟩ := boundaryOps.bordismClass_surjective y
    obtain ⟨C, rfl⟩ := boundaryOps.bordismClass_surjective z
    exact boundaryOps.bordismClass_iso (boundaryOps.assoc A B C)
  add_comm x y := by
    obtain ⟨A, rfl⟩ := boundaryOps.bordismClass_surjective x
    obtain ⟨B, rfl⟩ := boundaryOps.bordismClass_surjective y
    exact boundaryOps.bordismClass_iso (boundaryOps.swap A B)
  zero_add x := by
    obtain ⟨A, rfl⟩ := boundaryOps.bordismClass_surjective x
    exact (boundaryOps.bordismClass_iso (boundaryOps.unitL A)).symm
  add_zero x := by
    obtain ⟨A, rfl⟩ := boundaryOps.bordismClass_surjective x
    exact (boundaryOps.bordismClass_iso (boundaryOps.unitR A)).symm
  neg_add_cancel x := by
    obtain ⟨A, rfl⟩ := boundaryOps.bordismClass_surjective x
    exact (boundaryOps.bordismClass_eq (boundaryOps.post (boundaryOps.swap A (kets.bar A))
      (kets.ketBordism A A (cylinders.cyl A 1)))).symm
  nsmul := nsmulRec
  zsmul := zsmulRec

end BoundaryOps
end Wormholes.TracePairingData
