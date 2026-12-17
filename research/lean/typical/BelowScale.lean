import IntegerEdge
import ExactWindow

/-!
# Concrete sequences of subcritical budgets
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s h m K t j : ℕ} {H R : Graph n 2} {A F : Finset (Point n)} {X B : Point n}
variable {x y z u d a b γ C D T : ℝ}
open Trim Face Escape
variable {δ ξ ε α : ℝ} {M N : ℕ} {W : Dictionary n}
variable {c : ℝ}
open Buckets
variable {err : ℕ → ℝ} {pieces : ℕ → ℕ}


theorem left_exact (hM : ∀ᶠ n in atTop, 0 < pieces n)
    (rate : Tendsto (fun n => Real.log (pieces n) / scale 2 n) atTop
        (𝓝 (((m+1:ℕ):ℝ)*Real.log 2)))
    (ht : Tendsto (fun n => Buckets.norm m n (pieces n)) atTop (𝓝 0)) :
    Sharp 2 pieces (fun _ => 0) (2*ratio (m+1)^2) := by
  have hv : previous m 2 = 2*ratio (m+1)^2 := by
    rw [previous,FirstWindow.two_cap]
    unfold ratio
    rw [pow_succ]
    ring_nf
  rw [← hv]
  exact left_law (by norm_num) le_rfl (fun _ _ => Eventually.of_forall
    fun _ => (Real.exp_pos _).le) (Eventually.of_forall fun _ => le_rfl)
    (Or.inl rfl) hM rate ht

def slow (m : ℕ) (n : ℕ) := ⌈(n:ℝ)^(m+1)/scale 2 n^(m+1)⌉₊

theorem one_unit (hn : 0 < n) (h : ℕ) :
    (n:ℝ)^h = Real.exp (h*Real.log 2*scale 2 n) := by
  rw [mul_assoc,graph_log hn,Real.exp_nat_mul,Real.exp_log (by positivity)]

theorem fits (m : ℕ) : ∀ᶠ n in atTop,
    (0 < slow m n) ∧ (slow m n:ℝ) ≤ (n:ℝ)^(m+1) ∧
      Buckets.norm m n (slow m n) ≤ 2/scale 2 n := by
  have hp : 0 < ((m+1:ℕ):ℝ)*Real.log 2 := mul_pos (by positivity) log2_pos
  filter_upwards [margin (le_refl 2) hp 1 (m+1),eventually_gt_atTop (0:ℕ),
    (scale_top (le_refl 2)).eventually_ge_atTop 1] with n ha hn hr
  have hr₀ : 0 < scale 2 n := by linarith
  rw [← one_unit hn,one_mul] at ha
  have h : 1 ≤ (n:ℝ)^(m+1)/scale 2 n^(m+1) := (one_le_div (by positivity)).mpr ha
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · rw [← Nat.cast_pow,Nat.cast_le]
    exact Nat.ceil_le.mpr (show (n:ℝ)^(m+1)/scale 2 n^(m+1) ≤ (↑(n^(m+1):ℕ):ℝ)
      by rw [Nat.cast_pow];exact div_le_self (by positivity) (one_le_pow₀ hr))
  have H : (slow m n:ℝ) ≤ 2*((n:ℝ)^(m+1)/scale 2 n^(m+1)) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [h])
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H
    (pow_nonneg hr₀.le m)) (pow_nonneg (Nat.cast_nonneg n) (m+1))).trans_eq
  rw [pow_succ (scale 2 n)]
  field_simp

theorem slow_law (m : ℕ) :
    Tendsto (fun n => Real.log (slow m n) / scale 2 n) atTop
        (𝓝 (((m+1:ℕ):ℝ)*Real.log 2)) ∧
    Tendsto (fun n => Buckets.norm m n (slow m n)) atTop (𝓝 0) := by
  constructor
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [fits m,margin (le_refl 2) (sub_pos.mpr ha) 2 (m+1),
        (scale_top (le_refl 2)).eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
        with n hs hb hr hn
      rw [lt_div_iff₀ hr,Real.lt_log_iff_exp_lt (by exact_mod_cast hs.1)]
      apply lt_of_lt_of_le _ (Nat.le_ceil _)
      rw [lt_div_iff₀ (by positivity),one_unit hn]
      rw [sub_mul,Real.exp_sub,le_div_iff₀ (by positivity)] at hb
      nlinarith only [hb,mul_pos (Real.exp_pos (a*scale 2 n)) (pow_pos hr (m+1))]
    intro a ha
    filter_upwards [fits m,(scale_top (le_refl 2)).eventually_gt_atTop 0,
      eventually_gt_atTop (0:ℕ)] with n hs hr hn
    rw [div_lt_iff₀ hr,Real.log_lt_iff_lt_exp (by exact_mod_cast hs.1)]
    apply hs.2.1.trans_lt
    rw [one_unit hn]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right ha hr)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((scale_top (le_refl 2)).const_div_atTop 2)
  · filter_upwards [(scale_top (le_refl 2)).eventually_ge_atTop 0] with n hn
    unfold Buckets.norm
    positivity
  exact (fits m).mono fun _ h => h.2.2

theorem sharp_slow (m : ℕ) :
    Sharp 2 (slow m) (fun _ => 0) (2*ratio (m+1)^2) :=
  left_exact ((fits m).mono fun _ h => h.1) (slow_law m).1 (slow_law m).2

end
end Typical.Links
