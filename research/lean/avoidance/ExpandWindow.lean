import ExpandCode

/-!
# Deletion bounds and truncation for the hard-core law
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem vertex (ha : 0 ≤ a) (K : Graph V) (W P : Finset V) (v : V) :
    ∑ Y ∈ (pool K W P).filter (v ∈ ·), a^Y.card ≤ a * ∑ Y ∈ pool K W P, a^Y.card := by
  rw [mul_sum]
  refine pay_by_decoding _ _ _ _ (insert v) (fun Y _ => by positivity) ?_
  intro Y hY
  obtain ⟨hy,hv⟩ := mem_filter.mp hY
  obtain ⟨hw,hl⟩ := mem_filter.mp hy
  refine ⟨Y.erase v,mem_filter.mpr ⟨mem_powerset.mpr
    ((erase_subset _ _).trans (mem_powerset.mp hw)),
    hl.mono (union_subset_union_right (erase_subset _ _))⟩,insert_erase hv,?_⟩
  have h : Y.card = (Y.erase v).card+1 :=
    (card_insert_of_notMem (notMem_erase v Y) |>.symm.trans (by rw [insert_erase hv])).symm
  conv_lhs => rw [h,pow_succ']

theorem moment (ha : 0 ≤ a) (K : Graph V) (W P : Finset V) :
    ∑ Y ∈ pool K W P, a^Y.card * Y.card ≤ a * W.card * ∑ Y ∈ pool K W P, a^Y.card := by
  calc
    _ = ∑ v ∈ W, ∑ Y ∈ (pool K W P).filter (v ∈ ·), a^Y.card := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun Y hy => ?_
      have he : W.filter (· ∈ Y) = Y :=
        filter_mem_eq_inter |>.trans (inter_eq_right.mpr (mem_powerset.mp (mem_filter.mp hy).1))
      rw [←sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ _ ∈ W, a * ∑ Y ∈ pool K W P, a^Y.card := sum_le_sum fun v _ => vertex ha K W P v
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

theorem enough (ha : 0 < a) (K : Graph V) (W P : Finset V) :
    ∑ Y ∈ pool K W P, a^Y.card ≤ 2 * ∑ Y ∈ window K W P (2*a*W.card), a^Y.card := by
  by_cases hw : W.card = 0
  · have he : window K W P (2*a*W.card) = pool K W P := by
      refine filter_true_of_mem fun Y hy => ?_
      have := card_le_card (mem_powerset.mp (mem_filter.mp hy).1)
      rw [show Y.card = 0 by omega,hw];simp
    rw [he]
    linarith [sum_nonneg (s:=pool K W P) (f:=fun Y => a^Y.card) fun _ _ => by positivity]
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
  let z := 2*a*W.card
  have hz : 0 < z := by unfold z; positivity
  let R := (pool K W P).filter fun Y => ¬ (Y.card:ℝ) ≤ z
  have hu : z * (∑ Y ∈ R, a^Y.card) ≤ a*W.card * ∑ Y ∈ pool K W P, a^Y.card := by
    rw [mul_sum]
    refine (sum_le_sum (g:=fun Y => a^Y.card * (Y.card:ℝ)) (fun Y hy => ?_)).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
        (moment ha.le K W P))
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_of_not_ge (mem_filter.mp hy).2) (by positivity)
  have he : ∑ Y ∈ window K W P z, a^Y.card + ∑ Y ∈ R, a^Y.card =
      ∑ Y ∈ pool K W P, a^Y.card :=
    sum_filter_add_sum_filter_not _ _ _
  have hr : 2 * (∑ Y ∈ R, a^Y.card) ≤ ∑ Y ∈ pool K W P, a^Y.card := by
    refine le_of_mul_le_mul_left ?_ (mul_pos ha hw')
    unfold z at hu; linarith
  change _ ≤ 2 * ∑ Y ∈ window K W P z, a^Y.card
  linarith

end
end Flagship.Containers.Routing.Expansion
