import HullTransport

/-!
# Comparison with the directional derivative of the union polynomial
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}


theorem trial_cover (he : ∀ E ∈ H, E.Nonempty) (hx : X ∈ hull H) :
    Covers (pins X ∪ live H X) H := by
  constructor
  · intro E hE
    by_cases hh : E ⊆ X
    · obtain ⟨v,hv⟩ := he E hE
      exact ⟨{v},mem_union_left _ (mem_image.mpr ⟨v,hh hv,rfl⟩),singleton_subset_iff.mpr hv⟩
    obtain ⟨F,hf,hsub⟩ := trim_cover (tails H X) (E \ X)
      (is_tail.mpr ⟨⟨E,hE,rfl⟩,sdiff_nonempty.mpr hh⟩)
    exact ⟨F,mem_union_right _ hf,hsub.trans sdiff_subset⟩
  intro F hf
  rcases mem_union.mp hf with h|h
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨E,hE,hm,-⟩ := in_hull.mp hx v hv
    exact ⟨singleton_nonempty _,E,hE,singleton_subset_iff.mpr hm⟩
  obtain ⟨⟨E,hE,hb⟩,hn⟩ := lives h
  exact ⟨hn,E,hE,hb ▸ sdiff_subset⟩

theorem trial (he : ∀ E ∈ H, E.Nonempty) (q : V → ℝ) :
    ∃ G, Covers G H ∧ ∀ X ∈ hull H, price q G ≤ price q (pins X ∪ live H X) := by
  obtain ⟨X,hx,h⟩ := exists_min_image (hull H) (fun X => price q (pins X ∪ live H X))
    ⟨∅,empty_in H⟩
  exact ⟨_,trial_cover he hx,h⟩

theorem pins_eq (q : V → ℝ) (Y : Finset V) : price q (pins Y) = ∑ v ∈ Y, q v := by
  have hi : Set.InjOn (fun v : V => ({v} : Finset V)) (Y : Set V) := by
    intro v _ u _ hv
    simpa using hv
  simp only [price,pins,sum_image hi,prod_singleton]

def poly (H : Graph V) (w : V → ℝ) : ℝ := ∑ X ∈ hull H, ∏ v ∈ X, w v
def slope (H : Graph V) (q w : V → ℝ) : ℝ :=
  ∑ X ∈ hull H, ∑ u ∈ X, (1+w u)*q u * ∏ v ∈ X.erase u, w v

theorem poly_one (hw : ∀ v, 0 ≤ w v) (H : Graph V) : 1 ≤ poly H w := by
  simpa [poly] using single_le_sum (f:=fun X => ∏ v ∈ X, w v)
    (fun _ _ => prod_nonneg fun v _ => hw v) (empty_in H)

theorem slope_bound (hq : ∀ v, 0 ≤ q v) (hw : ∀ v, q v ≤ w v)
    (ht : ∀ X ∈ hull H, m ≤ price q (pins X ∪ live H X)) :
    m * poly H w ≤ slope H q w := by
  unfold poly slope
  rw [mul_sum]
  calc
    _ ≤ ∑ X ∈ hull H, ((∏ v ∈ X, w v)*price q (pins X) +
        (∏ v ∈ X, w v)*price q (live H X)) := by
      refine sum_le_sum fun X hx => ?_
      rw [←mul_add,mul_comm m]
      exact mul_le_mul_of_nonneg_left ((ht X hx).trans (subadd hq _ _))
        (prod_nonneg fun v _ => (hq v).trans (hw v))
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine (add_le_add le_rfl (transport hq hw H)).trans_eq ?_
      rw [←sum_add_distrib]
      refine sum_congr rfl fun X _ => ?_
      rw [pins_eq,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      rw [←mul_prod_erase _ w hv]
      ring


end Growth
end
end Flagship.Containers.Fragments
