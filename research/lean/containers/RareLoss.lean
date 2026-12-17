import RareVolume

/-!
# Avoidance of the lower-rank exceptional family
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

theorem log_increment (hx : 0 < x) (he : 0 ≤ e) (hb : x-y ≤ x*(1/2))
    (hh : x-y ≤ e*x) : -Real.log y ≤ -Real.log x + 2*e := by
  have hy : 0 < y := by linarith
  have hm : x/y ≤ 1+2*e := (div_le_iff₀ hy).mpr (by nlinarith)
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hl
  linarith

theorem rare_bound (ht : 0 ≤ t) (hc : 0 ≤ c) (hz : 1 ≤ z) (hn : (W.card:ℝ) ≤ z)
    (h : c*z^2 ≤ 1/64) (hx : Legal H X) (s : ℕ) :
    D (rare H W X t c s) W t ∅ ≤ (1+1/(8*z)) * D H W t X := by
  have hp : 0 < z := by linarith
  obtain ⟨hu,hv⟩ := volume hc hz hn h
  have hw := (volume_bill hc (rare_rank H W X t c s).base).trans hv
  have hl := Z_pos ht hx W
  have hd := D_nn ht hx W
  have hk : 1 / (32*z) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [add_mul,one_mul]
  conv_rhs => rhs; rw [show 1 / (8*z) * D H W t X = 2*(2 * D H W t X * (1/(32*z))) by ring]
  refine log_increment hl (by positivity) ?_ ?_
  · have hh := remove_rel (H := H) (W := W) (X := X) (c := c) (s := s) (u := 1)
      ht fun _ _ => pow_le_one₀ (chance_nn ht) (chance_top _).le
    rw [one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hw.trans hk) hl.le)
  · have hh := remove_rel (s := s) ht (fun _ hs => rare_chance ht hc hu hx (W := W) hs)
    exact (hh.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans_eq (by ring)

def cutoff (j : ℕ) := (1/2:ℝ)^(4*j)

theorem cut_small (hj : 4 ≤ j) :
    cutoff j * ((2:ℝ)^j)^2 ≤ 1/64 := by
  have hh : (2:ℝ)^6 ≤ 2^(j*2) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [cutoff,one_div,inv_pow,←pow_mul,show 4*j = j*2+j*2 by omega,pow_add]
  norm_num at hh
  field_simp
  linarith

end Sprinkle

end
end Flagship.Containers.Routing
