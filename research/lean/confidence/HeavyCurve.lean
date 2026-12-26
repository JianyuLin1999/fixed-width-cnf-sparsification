import HeavyScalar

/-!
# Comparison for a second block of vertices

At time `s`, one site of an edge has been sampled for time `s` and
the other `k` sites for time `t`. Along this curve the coefficient in the
linear comparison is the total weight of a vertex cover.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}

variable {s M : ℝ}

def cap (t : ℝ) (k : ℕ) (s : ℝ) := miss t k + exp (-s)*(1-miss t k)

def value (t : ℝ) (k : ℕ) (T s : ℝ) := exp (log (cap t k s)*T)

def forced (t : ℝ) (k : ℕ) (T s : ℝ) := miss t k * value t k T s / cap t k s

theorem cap_diag (t : ℝ) (k : ℕ) : cap t k t = miss t (k+1) := by
  rw [cap,miss_succ]
  ring

theorem cap_lower (ht : 0 ≤ t) (k : ℕ) (hs : s ≤ t) : miss t (k+1) ≤ cap t k s := by
  rw [←cap_diag,cap,cap]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hs))
    (sub_nonneg.mpr (miss_unit ht k))) _

theorem cap_pos (ht : 0 ≤ t) (k : ℕ) (hs : s ≤ t) : 0 < cap t k s :=
  (miss_pos ht (Nat.succ_pos k)).trans_le (cap_lower ht k hs)

theorem value_zero (t : ℝ) (k : ℕ) (T : ℝ) : value t k T 0 = 1 := by
  simp [value,cap]

theorem forced_le (ht : 0 ≤ t) (k : ℕ) (hs : s ≤ t) (T : ℝ) :
    forced t k T s ≤ value t k T s := by
  rw [forced,div_le_iff₀ (cap_pos ht k hs),mul_comm (miss _ _)]
  exact mul_le_mul_of_nonneg_left
    ((miss_mono ht (Nat.le_succ _)).trans (cap_lower ht k hs)) (exp_nonneg _)

theorem value_deriv (ht : 0 ≤ t) (k : ℕ) (hs : s ≤ t) (T : ℝ) :
    HasDerivAt (value t k T) (T*(forced t k T s - value t k T s)) s := by
  have hp := cap_pos ht k hs
  have h : HasDerivAt (cap t k) (miss t k - cap t k s) s := by
    refine ((((hasDerivAt_id' s).neg.exp).mul_const (1-miss t k)).const_add
      (miss t k)).congr_deriv ?_
    simp only [cap,Pi.neg_apply]
    ring
  refine (((h.log hp.ne').mul_const T).exp).congr_deriv ?_
  unfold forced value
  field_simp

/-- Multiplication by `exp (M*s)` gives an increasing difference. -/
theorem compare {Z D : ℝ → ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ t)
    (hM : T ≤ M) (h₀ : Z 0 ≤ 1)
    (hd : ∀ x, HasDerivAt Z (D x) x)
    (h : ∀ x, 0 ≤ x → x ≤ t → D x ≤ M*(forced t k T x - Z x)) :
    Z s ≤ value t k T s := by
  let F (x : ℝ) := exp (M*x)*(value t k T x - Z x)
  let G (x : ℝ) := exp (M*x) *
    (M*(value t k T x - Z x) + T*(forced t k T x - value t k T x) - D x)
  have hf (x) (hx : x ≤ t) : HasDerivAt F (G x) x := by
    refine ((((hasDerivAt_id' x).const_mul M).exp).fun_mul
      ((value_deriv ht k hx T).sub (hd x))).congr_deriv ?_
    simp only [G,Pi.sub_apply]
    ring
  have hm : MonotoneOn F (Set.Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=G) (convex_Icc _ _)
    · exact fun x hx => (hf x hx.2).continuousAt.continuousWithinAt
    · exact fun x hx => (hf x (interior_subset hx).2).hasDerivWithinAt
    intro x hx
    obtain ⟨hu,hv⟩ := interior_subset hx
    apply mul_nonneg (exp_nonneg _)
    linarith only [h x hu hv,mul_nonneg (sub_nonneg.mpr hM)
      (sub_nonneg.mpr (forced_le ht k hv T))]
  have h₁ := hm (Set.left_mem_Icc.mpr ht) ⟨hs,hst⟩ hs
  have h₂ : 0 ≤ F 0 := by
    unfold F
    rw [value_zero]
    exact mul_nonneg (exp_nonneg _) (sub_nonneg.mpr h₀)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h₂.trans h₁) (exp_pos _))

end
end Flagship.Containers.Routing.Precision.Heavy
