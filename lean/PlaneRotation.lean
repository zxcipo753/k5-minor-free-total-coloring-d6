
import LeanPool.K5MinorFreeChoosability.Planar.Nonplanar
import FourColor.Coloring

namespace PlanarTotal.PlaneRotation

open SimpleGraph Equiv LeanPool.K5MinorFreeChoosability
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

/-- Use the cycles around vertices as faces of the dual hypermap. -/
def dual (M : PlaneMap G) : FourColor.Hypermap G.Dart where
  edge := dartSymm G
  node := M.facePerm⁻¹
  face := M.rot
  node_face_edge := by rw [mul_assoc]; exact inv_mul_cancel _

private theorem components (M : PlaneMap G) :
    (dual M).gcompSetoid=compSetoid M.rot (dartSymm G) := by
  let r := compSetoid M.rot (dartSymm G)
  have around (x : G.Dart) : r x (M.facePerm x) :=
    r.trans (compSetoid_right _ _ x) (compSetoid_left _ _ _)
  apply le_antisymm
  · intro x y rel
    induction rel with
    | rel x y step =>
      rcases step with rfl | rfl | rfl
      · exact compSetoid_right _ _ x
      · simpa [dual] using r.symm (around (M.facePerm⁻¹ x))
      · exact compSetoid_left _ _ x
    | refl x => exact r.refl x
    | symm x y _ ih => exact r.symm ih
    | trans x y z _ _ h k => exact r.trans h k
  · intro x y rel
    exact compSetoid_le (dual M).gcompSetoid (σ:=M.rot) (α:=dartSymm G)
      (fun z => Relation.EqvGen.rel _ _ ((dual M).glink_face z))
      (fun z => Relation.EqvGen.rel _ _ ((dual M).glink_edge z)) rel

theorem planar (M : PlaneMap G) : (dual M).Planar := by
  have eq := M.eulerDefect_eq_zero
  have comp : (dual M).compCount=numComponents M.rot (dartSymm G) := by
    unfold FourColor.Hypermap.compCount; rw [components]; rfl
  change (Nat.card G.Dart : ℤ)+2*(numComponents M.rot (dartSymm G) : ℤ)-
    (FourColor.cycleCount M.rot : ℤ)-(FourColor.cycleCount (dartSymm G) : ℤ)-
    (FourColor.cycleCount M.facePerm : ℤ)=0 at eq
  unfold FourColor.Hypermap.Planar FourColor.Hypermap.genus FourColor.Hypermap.EulerLhs
    FourColor.Hypermap.EulerRhs
  rw [comp]
  change (2*numComponents M.rot (dartSymm G)+Nat.card G.Dart -
    (FourColor.cycleCount (dartSymm G)+(FourColor.cycleCount M.facePerm⁻¹+
      FourColor.cycleCount M.rot)))/2=0
  rw [FourColor.cycleCount_inv]; omega

theorem bridgeless (M : PlaneMap G) : (dual M).Bridgeless := by
  intro d same
  have eq : d.fst=d.symm.fst := sameCycle_of_step (Setoid.ker (fun t : G.Dart => t.fst))
    (fun x => (M.isRotationSystem.fst_apply x).symm) same
  exact d.adj.ne eq

private def encode : FourColor.Color → Fin 4
  | .c0 => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3

private theorem encodeInj : Function.Injective encode := by decide +kernel

/-- A face colouring of this dual gives an ordinary vertex colouring,
including for disconnected graphs and isolated vertices. -/
theorem colorable (M : PlaneMap G) (col : (dual M).FourColorable) : G.Colorable 4 := by
  classical
  obtain ⟨k,hk⟩ := col
  let c (x : V) := if h : ∃ d : G.Dart, d.fst=x then k h.choose else FourColor.Color.c0
  have read (d : G.Dart) : c d.fst=k d := by
    have h : ∃ e : G.Dart, e.fst=d.fst := ⟨d,rfl⟩
    dsimp [c]; rw [dite_eq_left h]
    exact FourColor.congr_of_sameCycle hk.face (M.isRotationSystem.sameCycle _ _ h.choose_spec)
  refine ⟨Coloring.mk (fun x => encode (c x)) ?_⟩
  intro x y edge eq
  let d : G.Dart := ⟨(x,y),edge⟩
  exact hk.edge d ((read d.symm).symm.trans ((encodeInj eq).symm.trans (read d)))

/-- Transfer the usual combinatorial four-colour theorem to vertices of a
finite simple graph equipped with a genus-zero rotation. Relabelling the
darts through a graph on a finite ordinal permits an arbitrary vertex universe. -/
theorem vertexFour {V : Type*} [Finite V] {G : SimpleGraph V} (embedding : IsPlanar G)
    (fourMaps : ∀ {D : Type} [Finite D] (H : FourColor.Hypermap D), H.PlanarBridgeless → H.FourColorable) :
    G.Colorable 4 := by
  classical
  let _ := Fintype.ofFinite V
  let e := G.overFinIso (n:=Fintype.card V) rfl
  obtain ⟨M⟩ := isPlanar_of_iso embedding e.symm
  exact Colorable.of_hom e.toHom (colorable M (fourMaps (dual M) ⟨planar M,bridgeless M⟩))

#print axioms PlanarTotal.PlaneRotation.vertexFour
#print axioms PlanarTotal.PlaneRotation.planar
#print axioms PlanarTotal.PlaneRotation.bridgeless
#print axioms PlanarTotal.PlaneRotation.colorable

end PlanarTotal.PlaneRotation
