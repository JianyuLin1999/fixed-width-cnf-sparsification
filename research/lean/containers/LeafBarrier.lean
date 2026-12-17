import LeafCostBound
import LeafRemoval

/-!
# Any certificate theorem of this form needs linearly many levels
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}

def width (b d : ℝ) := 2*(1+8*d*b)

theorem spare (hm : 0 < m) (hd : 0 < d)
    (hc : Certificate (d*(1/m)) (garden s n m) univ h k)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (h:ℝ) ≤ ((h:ℝ)+8*d*n*s)*z + h*(2:ℝ)^k*(1-z)^s := by
  obtain ⟨A,ha,hr,hp⟩ := hc
  obtain ⟨E,he,hE⟩ := some_small_core hp (by positivity) (core s n m)
  have hl : ((E ∩ core s n m).card:ℝ) ≤ h+8*d*n*s := by
    rw [size_core] at hE
    refine hE.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  have hd' := distance (sub_nonneg.mpr hz') (sub_le_self (1:ℝ) hz) E
    (h := h) (fun I hI => hr I hI E he)
  rw [sub_sub_cancel] at hd'
  refine hd'.trans (add_le_add (mul_le_mul_of_nonneg_right hl hz) ?_)
  have hu : (E.card:ℝ) ≤ h*(2:ℝ)^k := by exact_mod_cast (ha _ he).2.le
  exact mul_le_mul_of_nonneg_right hu (pow_nonneg (sub_nonneg.mpr hz') _)

theorem decay (hz' : z ≤ 1) (hw : (k:ℝ)+1 ≤ s*z) :
    (2:ℝ)^k * (1-z)^s < 1/2 := by
  have he : (2:ℝ) < Real.exp 1 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mp
    linarith [Real.log_two_lt_d9]
  have hf : 1-z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  calc
    _ ≤ Real.exp 1 ^ k * Real.exp (-z) ^ s :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) he.le _)
        (pow_le_pow_left₀ (sub_nonneg.mpr hz') hf _) (pow_nonneg (sub_nonneg.mpr hz') _)
        (by positivity)
    _ ≤ Real.exp (-1) := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    _ < _ := by
      rw [Real.exp_neg,one_div]
      exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr he

theorem obstruction (hh : 0 < h) (hm : 0 < m) (hd : 0 < d) (hb : 0 < b)
    (hy : (↑(n*(s+1) : ℕ) : ℝ) ≤ b*h)
    (hc : Certificate (d*(1/m)) (garden s n m) univ h k) :
    (s:ℝ) < width b d * ((k:ℝ)+1) := by
  let z := (width b d)⁻¹
  have hw : 1 ≤ width b d := by unfold width; nlinarith [mul_pos hd hb]
  have hw' : 0 < width b d := by linarith
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := inv_le_one_of_one_le₀ hw
  have ha : (h:ℝ) ≤ (h:ℝ)/2 + h*(2:ℝ)^k*(1-z)^s := by
    refine (spare hm hd hc hz hz').trans (add_le_add ?_ le_rfl)
    rw [show z = (width b d)⁻¹ from rfl,←div_eq_mul_inv,div_le_iff₀ hw']
    have hn : (n:ℝ)*s ≤ b*h := by push_cast at hy; linarith [(show 0 ≤ (n:ℝ) by positivity)]
    unfold width
    nlinarith [mul_le_mul_of_nonneg_left hn hd.le]
  by_contra! hl
  have hℓ : (k:ℝ)+1 ≤ s*z := by
    unfold z
    rw [←div_eq_mul_inv,le_div_iff₀ hw',mul_comm]
    exact hl
  have hδ := mul_lt_mul_of_pos_left (decay hz' hℓ) (show (0:ℝ) < h by positivity)
  linarith

end
end Flagship.Containers.Routing.Leaves
