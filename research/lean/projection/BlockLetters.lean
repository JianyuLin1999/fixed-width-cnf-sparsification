import Designs

/-!
# Local point choices and their active labels

There is at most one zero in a pool. The missing zero is represented
by none. A slot contributes one label if all its parts are occupied.
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section

abbrev Digit (r g : ℕ) := Fin r → Fin g
abbrev Letter (r g : ℕ) := Fin r → Option (Fin g)
abbrev Core (r d g : ℕ) := Tag r d × Digit r g
abbrev Word (r g w : ℕ) := Fin w → Letter r g

variable {r d w g : ℕ}

def lift (x : Digit r g) : Letter r g := fun i => some (x i)

theorem lift_inj : Function.Injective (lift (r:=r) (g:=g)) := by
  intro x y h
  exact funext fun i => Option.some.inj (congrFun h i)

def complete (r g : ℕ) : Finset (Letter r g) := univ.image lift
def partials (r g : ℕ) := (complete r g)ᶜ

theorem complete_card (r g : ℕ) : (complete r g).card = g^r := by
  rw [complete,card_image_of_injective _ lift_inj,card_univ]
  simp [Digit]

theorem complete_size (r g : ℕ) : ((complete r g).card:ℝ) = size (Digit r g) := by
  rw [complete,card_image_of_injective _ lift_inj,card_univ,size]

theorem digit_size (r g : ℕ) : size (Digit r g) = (g:ℝ)^r := by simp [size,Digit]

theorem partials_card (r g : ℕ) :
    (partials r g).card + g^r = (g+1)^r := by
  rw [← complete_card,partials,card_compl_add_card]
  simp [Letter]

def atom (b : Tag r d) (x : Letter r g) : Finset (Core r d g) :=
  univ.filter fun a => a.1 = b ∧ x = lift a.2

theorem atom_lift (b : Tag r d) (x : Digit r g) : atom b (lift x) = {(b,x)} := by
  ext a
  simp [atom,lift_inj.eq_iff,Prod.ext_iff,eq_comm]

theorem atom_empty (b : Tag r d) {x : Letter r g} (h : x ∈ partials r g) :
    atom b x = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  intro a ha
  have hx := (mem_filter.mp ha).2.2
  exact mem_compl.mp h (mem_image.mpr ⟨a.2,mem_univ _,hx.symm⟩)

theorem atom_size (b : Tag r d) (x : Letter r g) : (atom b x).card ≤ 1 := by
  by_cases hx : x ∈ complete r g
  · obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    rw [atom_lift,card_singleton]
  rw [atom_empty b (mem_compl.mpr hx),card_empty]
  omega

def active (z : Plan r d w) (x : Word r g w) :=
  univ.biUnion fun i => atom (z i) (x i)

theorem active_mem {z : Plan r d w} {x : Word r g w} {a : Core r d g} :
    a ∈ active z x ↔ ∃ i, z i = a.1 ∧ x i = lift a.2 := by
  simp [active,atom,eq_comm]

theorem disjoint {z : Plan r d w} (hz : Function.Injective z) (x : Word r g w) :
    (↑(univ : Finset (Fin w)) : Set (Fin w)).PairwiseDisjoint (fun i => atom (z i) (x i)) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro a ha hb
  exact hij (hz ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1))

theorem active_size {z : Plan r d w} (hz : Function.Injective z) (x : Word r g w) :
    ((active z x).card:ℝ) = ∑ i, ((atom (z i) (x i)).card:ℝ) := by
  rw [active,card_biUnion (disjoint hz x),Nat.cast_sum]

theorem active_le (z : Plan r d w) (x : Word r g w) : (active z x).card ≤ w := by
  refine card_biUnion_le.trans ((sum_le_sum (fun i _ => atom_size (z i) (x i))).trans ?_)
  simp

theorem active_hits {z : Plan r d w} (hz : Function.Injective z) (x : Word r g w)
    (D : Finset (Core r d g)) :
    hits (active z x) D = ∑ i, hits (atom (z i) (x i)) D := by
  have he {A : Type} (U V : Finset A) :
      hits U V = ∑ a ∈ U, if a ∈ V then (1:ℝ) else 0 := by
    rw [hits,← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter]
  simp_rw [he,active]
  rw [sum_biUnion (disjoint hz x)]

end
end Robust.Design
