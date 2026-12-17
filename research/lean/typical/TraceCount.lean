import MarkedFaces

/-!
# Charging each marked set once per possible last position
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


theorem law_mono {f g : Point n → ℝ}
    (h : ∀ X, X.card = i → f X ≤ g X) : law A i f ≤ law A i g :=
  avg_mono fun _ _ => avg_mono fun X hx => h X (mem_powersetCard.mp hx).2

theorem val_erase (F : Finset (Point n)) (X : Point n) (v : Fin n) :
    val F X ≤ val F (X.erase v) := by
  unfold val
  by_cases he : Free F X
  · have h : Free F (X.erase v) := fun E hm hh => he E hm (hh.trans (erase_subset _ _))
    rw [flag_yes h]
    exact flag_le _
  rw [flag_no he]
  exact flag_nn _

theorem traces_step (ha : Uniform A j) (hi : i < j) (hg : Uniform G (s+1))
    (hs : s < h) (F : Finset (Point n)) :
    ((s:ℝ)+1) * traces A F G (i+1) ≤
      (i+1:ℝ) * tip A i (fun X v => val F X * hits G h X v) := by
  rw [traces,deleted _ ha hi,←law_mul,←law_mul]
  refine law_mono fun X hx => ?_
  have he : ((s:ℝ)+1)*(val F X * inside G X) =
      ∑ v ∈ X, val F X * inside (residualAt G v) (X.erase v) := by
    rw [←mul_sum,erase_total hg,Nat.cast_succ,mul_left_comm]
  rw [he,cut,avg,hx,Nat.cast_succ,mul_div_cancel₀ _ (by positivity : (i+1:ℝ) ≠ 0)]
  refine sum_le_sum fun v _ => ?_
  rw [link_hits hg hs]
  exact mul_le_mul_of_nonneg_right (val_erase _ _ _) (Nat.cast_nonneg _)

theorem freq_upper (hg : Uniform G (s+1)) (Y : Point n) (H : Graph n 2) :
    freq H G Y ≤ (2^s/(n:ℝ))*∑ v, flag (v ∈ row G Y) := by
  simp_rw [membership_flag]
  rw [sum_boole,filter_mem_eq_inter,univ_inter,freq]
  by_cases hh : (row G Y).Nonempty
  · obtain ⟨v,hv⟩ := hh
    rw [residual_rank hg v Y (residual_mem.mpr hv),div_mul_eq_mul_div,mul_comm ((2:ℝ)^s)]
    gcongr
    exact inter_subset_left
  simp [not_nonempty_iff_eq_empty.mp hh]

theorem cost_upper (hg : Uniform G (s+1)) (hs : s < h) (X : Point n) (H : Graph n 2) :
    cost H G h X ≤ (2^s/(n:ℝ))*∑ v, inside (residualAt G v) X := by
  apply (sum_le_sum (s:=short h X) fun Y _ => freq_upper hg Y H).trans
  rw [←mul_sum,sum_comm]
  simp_rw [←link_hits hg hs]
  exact le_rfl

theorem law_sum {ι : Type*} (A : Finset (Point n)) (i : ℕ) (K : Finset ι)
    (f : ι → Point n → ℝ) :
    law A i (fun X => ∑ y ∈ K, f y X) = ∑ y ∈ K, law A i (f y) := by
  simp only [law,avg_sum]

theorem cost_rule (hg : Uniform G (s+1)) (hs : s < h) :
    law A i (fun X => val F X * cost H G h X) ≤
      (2^s/(n:ℝ))*∑ v, traces A F (residualAt G v) i := by
  unfold traces
  rw [←law_sum,←law_mul]
  apply law_mono
  intro X _
  rw [←mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cost_upper hg hs X H) (flag_nn _)

end
end Typical.Survival
