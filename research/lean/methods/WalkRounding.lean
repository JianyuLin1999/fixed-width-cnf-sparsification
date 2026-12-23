import WalkSlice

/-!
# Rounding both indices when the rank is close to the number of clone subsets
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Gates
variable {j : ℕ}

def labels (l : ℝ) := ⌈l^2⌉₊
def base (l : ℝ) := l-5*log l
def ratio (l d : ℝ) := (d+2/l) / base l
def cap (l d : ℝ) := ratio l d + 1/l^2

theorem labels_bound (hl : 8 ≤ b) :
    0 < labels b ∧ b^2 ≤ (labels b:ℝ) ∧ (labels b:ℝ)+1 ≤ b^2+2 := by
  have h := Nat.le_ceil (b^2)
  have hp : 0 < b^2 := by nlinarith
  refine ⟨by exact_mod_cast hp.trans_le h,h,?_⟩
  unfold labels
  linarith only [Nat.ceil_lt_add_one hp.le]

theorem rounding (hl : 8 ≤ b) (ht : b/2 ≤ base b)
    (hd : 0 ≤ d) (hu : d ≤ 2*b^2)
    (hh : b^2 ≤ k) (hk : (k:ℝ)+1 ≤ b^2+2) :
    ∃ j : ℕ, (2:ℝ)*j ≤ b^5 ∧ (k+1:ℝ)*d + 2*b ≤ j*base b ∧
      (j:ℝ)/(k+1) ≤ cap b d := by
  have hp : 0 < b := by linarith
  have hb : 0 < base b := by linarith
  have ha : 0 ≤ ratio b d := div_nonneg (by positivity) hb.le
  let z := ((k:ℝ)+1)*ratio b d
  have hz : 0 ≤ z := by unfold z;positivity
  let u := ⌈z⌉₊
  have hv : z ≤ u := Nat.le_ceil z
  have hx : (u:ℝ) < z+1 := Nat.ceil_lt_add_one hz
  refine ⟨u,?_,?_,?_⟩
  · have hi : ratio b d ≤ 5*b := by
      rw [ratio,div_le_iff₀ hb]
      have h₀ : 2/b ≤ 1 := (div_le_one hp).mpr (by linarith)
      nlinarith only [hu,h₀,mul_le_mul_of_nonneg_left ht hp.le,hl,sq_nonneg (b-8)]
    have ht' : z ≤ (b^2+2)*(5*b) := mul_le_mul hk hi ha (by positivity)
    have h₁ : (8:ℝ)^2 ≤ b^2 := by gcongr
    have h₂ : 8^2*b^3 ≤ b^5 := by
      exact (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ b^3 by positivity)).trans_eq
        (by ring)
    nlinarith only [hx,ht',h₂,mul_le_mul_of_nonneg_right h₁ hp.le,hl]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hb.le)
    unfold z ratio
    rw [mul_assoc,div_mul_cancel₀ _ hb.ne',mul_add,←mul_div_assoc]
    exact add_le_add le_rfl ((le_div_iff₀ hp).mpr (by nlinarith only [hh]))
  · have hr : 1/((k:ℝ)+1) ≤ 1/b^2 :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    refine le_trans ?_ (add_le_add (le_refl (ratio b d)) hr)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < k+1),add_mul,
      div_mul_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]
    unfold z at hx
    linarith

end Gates

end
end Flagship.Containers.Routing.Half.Walk
