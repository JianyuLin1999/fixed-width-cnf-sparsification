import PrefixWindow

/-!
# Lower tail of the uniform solution size

Growth on every prefix implies deterministic expansion between
consecutive layers of the same host, up to any fixed subcritical cutoff.
-/
namespace Typical.Moments
open Finset Extensions Filter Induced Signal
open scoped Classical Topology
noncomputable section
variable {n k j Q : ℕ} {H : Graph n k} {B β γ h : ℝ}

def below (j : ℕ) (H : Graph n k) := (solutions (edges n k) H).filter fun X => X.card < j

theorem below_total (j : ℕ) (H : Graph n k) :
    ((below j H).card:ℝ) = ∑ i ∈ range j, ((layer i H).card:ℝ) := by
  have hm (X) (hx : X ∈ below j H) : X.card ∈ range j :=
    mem_range.mpr (mem_filter.mp hx).2
  have he (i) (hi : i ∈ range j) : (below j H).filter (fun X => X.card = i) = layer i H := by
    ext X
    simp only [below,layer,mem_filter]
    exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,hh.2 ▸ mem_range.mp hi⟩,hh.2⟩⟩
  have hh := sum_fiberwise_of_maps_to (g:=fun X : Point n => X.card) hm (fun _ => (1:ℝ))
  rw [← show (∑ _X ∈ below j H, (1:ℝ)) = (below j H).card by simp,← hh]
  exact sum_congr rfl fun i hi => by rw [he i hi]; simp

theorem layers_first (hk : 0 < k) (H : Graph n k) (j : ℕ) :
    ((j:ℝ)+1) * (layer (j+1) H).card = ∑ X ∈ layer j H, ((nexts H X).card:ℝ) := by
  have hh := sum_prefix hk H j 1 (fun _ => 1)
  have hi (Y) (hy : Y ∈ layer (j+1) H) :
      ∑ _X ∈ Y.powersetCard j, (1:ℝ) = (j:ℝ)+1 := by
    rw [sum_const,card_powersetCard,(mem_filter.mp hy).2,Nat.choose_symm_add,Nat.choose_one_right]
    simp
  have he (X : Point n) : (grows H X 1).card = (nexts H X).card := by
    rw [← joint_self,one_joint,both_self,card_image_of_injective _ singleton_injective]
  rw [sum_congr rfl hi,sum_const,nsmul_eq_mul,mul_comm] at hh
  simpa only [mul_one,he] using hh

theorem layer_expansion (hk : 0 < k) (hr : Rows H Q h) (hj : j < Q)
    (hb : 2*B*Q ≤ loss n k Q) (hB : 0 ≤ B) (hh : h ≤ 1/2) :
    B * (layer j H).card ≤ ((layer (j+1) H).card:ℝ) := by
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
  rw [layers_first hk,← mul_assoc,mul_comm _ ((layer j H).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun X hX => ?_
  have hc := (mem_filter.mp hX).2
  have hs : X.card ≤ Q := hc.le.trans hj.le
  apply le_trans _ (hr.single hs).1
  have hu : (j:ℝ)+1 ≤ Q := by exact_mod_cast hj
  have hl : 0 ≤ loss n k X.card := by unfold loss; positivity
  linarith [mul_le_mul_of_nonneg_right hu hB,loss_anti n k hs,mul_le_mul_of_nonneg_right hh hl]

theorem expansion_power (hk : 0 < k) (hr : Rows H Q h) (hj : j ≤ Q)
    (hb : 2*B*Q ≤ loss n k Q) (hB : 0 ≤ B) (hh : h ≤ 1/2) :
    B^(Q-j) * (layer j H).card ≤ ((solutions (edges n k) H).card:ℝ) := by
  have he (l : ℕ) (hl : j+l ≤ Q) :
      B^l * (layer j H).card ≤ ((layer (j+l) H).card:ℝ) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',mul_assoc,← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) hB).trans
        (layer_expansion hk hr (by omega) hb hB hh)
  exact (he _ (Nat.add_sub_of_le hj).le).trans
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

theorem expansion_rate (hk : 2 ≤ k) (hg : 0 < γ) (hg' : γ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      2*Real.exp (c*Real.log n)*cutoff k γ n ≤ loss n k (cutoff k γ n) := by
  let c := (1-γ)/2
  have hc : 0 < c := by unfold c; linarith
  refine ⟨c,hc,?_⟩
  filter_upwards [log_margin hk hc 2 1,(scale_top hk).eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n hm hr hn
  have hh : (cutoff k γ n:ℝ) ≤ γ*scale k n := Nat.floor_le (by positivity)
  apply le_trans _ (loss_large hk hn hr.le hg.le hg'.le hh)
  have hl : 2*(cutoff k γ n:ℝ) ≤ Real.exp (c*Real.log n) := by
    rw [pow_one] at hm
    linarith [mul_le_of_le_one_left hr.le hg'.le]
  rw [show (1-γ)*Real.log n = c*Real.log n + c*Real.log n by unfold c; ring,
    Real.exp_add,mul_right_comm 2]
  exact mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le

/-- Both tails can be compared on the same r log n scale. -/
def costTail (k : ℕ) (D : ℝ) (n : ℕ) := Real.exp (-(D*scale k n * Real.log n))

theorem tiny_tail (hk : 2 ≤ k) {D : ℝ} (hd : 0 < D) (A : ℝ) :
    ∀ᶠ n in atTop, costTail k D n ≤ price A (scale k n)/8 := by
  have ht := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop hd
  filter_upwards [ht.eventually_ge_atTop (A+Real.log 8),(scale_top hk).eventually_ge_atTop 1]
    with n hn hr
  change A+Real.log 8 ≤ D*Real.log n at hn
  have hs := mul_le_mul_of_nonneg_right hn (show 0 ≤ scale k n by linarith)
  rw [costTail,price,← Real.exp_log (by norm_num : (0:ℝ)<8),← Real.exp_sub,Real.exp_le_exp]
  linarith [le_mul_of_one_le_right (Real.log_pos (by norm_num : (1:ℝ)<8)).le hr]

theorem below_whp (hk : 2 ≤ k) (hb : 0 < β) (hb' : β < 1) :
    ∃ D : ℝ, 0 < D ∧ WHP k (fun n H =>
      ((below (cutoff k β n) H).card:ℝ) ≤ costTail k D n * (solutions (edges n k) H).card) := by
  obtain ⟨γ,hg,hg'⟩ := exists_between hb'
  obtain ⟨c,hc,he⟩ := expansion_rate hk (hb.trans hg) hg'
  let D := c*(γ-β)/2
  have hd : 0 < D := div_pos (mul_pos hc (sub_pos.mpr hg)) (by norm_num)
  refine ⟨D,hd,?_⟩
  apply WHP.mono (rows_whp hk (hb.trans hg) hg')
  filter_upwards [he,(tol_zero hk).eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    log_margin hk hd 1 1,(scale_top hk).eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with n h₁ h₂ h₃ hr hn H hR
  have hr₀ : 0 < scale k n := by linarith
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  let P := solutions (edges n k) H
  let z := D*scale k n*Real.log n
  let Q := cutoff k γ n
  have hrow (j) (hj : j ∈ range (cutoff k β n)) :
      ((layer j H).card:ℝ) ≤ Real.exp (-(z+z))*P.card := by
    have hh := mem_range.mp hj
    have hx : (j:ℝ)+1 ≤ β*scale k n :=
      (show (j:ℝ)+1 ≤ cutoff k β n by exact_mod_cast hh).trans (Nat.floor_le (by positivity))
    have hu : γ*scale k n < (Q:ℝ)+1 := Nat.lt_floor_add_one _
    have hj' : j ≤ Q := hh.le.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hg.le hr₀.le))
    have hw : (γ-β)*scale k n ≤ ((Q-j:ℕ):ℝ) := by rw [Nat.cast_sub hj']; linarith
    have hp : Real.exp (z+z) ≤ Real.exp (c*Real.log n)^(Q-j) := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      unfold z D
      linarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ c*Real.log n by positivity)]
    rw [Real.exp_neg,← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans
      (expansion_power (by omega) hR hj' h₁ (Real.exp_pos _).le h₂.le)
  have hq : (cutoff k β n:ℝ) ≤ Real.exp z := by
    rw [one_mul,pow_one] at h₃
    have hh : (cutoff k β n:ℝ) ≤ β*scale k n := Nat.floor_le (by positivity)
    apply hh.trans ((mul_le_of_le_one_left hr₀.le hb'.le).trans (h₃.trans ?_))
    apply Real.exp_le_exp.mpr
    unfold z
    linarith [le_mul_of_one_le_right (show 0 ≤ D*Real.log n by positivity) hr]
  rw [below_total]
  refine (sum_le_sum hrow).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add,show z + -(z+z) = -z by ring]
  rfl

end
end Typical.Moments
