import WalkIntermediate

/-!
# Finite relative bounds for reciprocal prices near the upper end
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Middle

theorem width_upper (hm : 0 < m) (hr : 0 < r)
    (hg : 8 ≤ gap m r) (hl : log m ≤ gap m r) (hw : 8 ≤ width m r) :
    capacity m r ≤ (gap m r + 2*log m) / width m r + 2 := by
  have hp : 0 < gap m r := by linarith
  have hf : 0 < width m r := by linarith
  have hc : gap m r ≤ m := by
    unfold gap
    linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) m),
      log_natCast_nonneg r,Nat.cast_nonneg (α:=ℝ) m]
  let a := (gap m r + 2*log m) / width m r
  let j := ⌈a⌉₊
  have ha : 0 ≤ a := div_nonneg (by linarith [log_natCast_nonneg m]) hf.le
  have hj : (j:ℝ) < a+1 := Nat.ceil_lt_add_one ha
  have ht : gap m r + 2*log m ≤ j * width m r := (div_le_iff₀ hf).mp (Nat.le_ceil a)
  have hh : 2*(j:ℝ) ≤ gap m r := by
    have h₁ : a ≤ 3 * gap m r / 8 := by
      unfold a
      rw [div_le_iff₀ hf]
      nlinarith
    linarith
  have hz := Single.ceiling hm hr (abundant hm hr hp hc hh ht)
  have hs : (j:ℝ) * survival m r ≤ j :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (live_le hm r)
  have hs' : (1:ℝ)/m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hm)
  change capacity m r ≤ a + 2
  linarith only [hs,hs',hz,hj]

def scaled (A : ℕ → ℕ → ℝ) (m r : ℕ) := A m r * width m r / gap m r

theorem squeeze (hm : 0 < m) (hr : 0 < r)
    (hg : 8 ≤ gap m r) (hl : log m ≤ gap m r) (hw : 8 ≤ width m r)
    {A : ℕ → ℕ → ℝ} (h₁ : threshold m r ≤ A m r) (h₂ : A m r ≤ capacity m r) :
    (1-1/width m r-log 2/gap m r) / (1+log (width m r)/width m r) ≤ scaled A m r ∧
    scaled A m r ≤ 1 + 4*(log m/gap m r) := by
  have hp : 0 < gap m r := by linarith
  have hf : 0 < width m r := by linarith
  have hn := log_nonneg (show 1 ≤ width m r by linarith)
  have hh : width m r ≤ log m := log_le_log (by positivity)
    (div_le_self (Nat.cast_nonneg _) (by linarith))
  have hx := (width_lower hm hr hp (by linarith)).trans h₁
  have hy := h₂.trans (width_upper hm hr hg hl hw)
  unfold scaled
  constructor
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx hf.le) hp.le)
    field_simp
  rw [div_le_iff₀ hp]
  have h := mul_le_mul_of_nonneg_right hy hf.le
  rw [add_mul,div_mul_cancel₀ _ hf.ne'] at h
  rw [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
  linarith only [h,hh]

end Middle

end
end Flagship.Containers.Routing.Half.Walk
