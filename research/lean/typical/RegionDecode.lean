import RegionKernel

/-!
# A finite deterministic decoder and the choice of its parameters
-/
namespace Typical.Face
open Finset Blocks Signal Filter
open scoped Classical Topology
noncomputable section
variable {n k p m : ℕ} {z θ C d ε : ℝ} {H D R : Graph n k}

/-- The comparison uses the planted clique count with replacement
as normalization, so it is valid for every input size. -/
def thick (p : ℕ) (C : ℝ) (D : Graph n k) : Prop :=
  price C p * (n:ℝ)^p ≤ (2:ℝ)^(p.choose k) * (p.factorial:ℝ) * (layer p D).card

def tilt (k m : ℕ) (z : ℝ) := z * (k*m).choose k / m
def errorFactor (k p : ℕ) : ℝ := (2:ℝ)^(p.choose k) * p.factorial * 2

theorem paint_bound (hm : 0 < m) (hz : 0 ≤ z)
    (hd : 0 ≤ d) (hR : (R.card:ℝ) ≤ d * n.choose k) :
    (2:ℝ)^((k*m).choose k) * ((k*m).factorial:ℝ) * mass (k*m) k (paint R z) ≤
      (n:ℝ)^(k*m) * (d + Real.exp (-tilt k m z))^m := by
  rw [mul_comm ((2:ℝ)^_), mul_assoc, paint_count]
  have hb : 0 ≤ tilt k m z := by unfold tilt; positivity
  have hp : k ≤ k*m := Nat.le_mul_of_pos_right k hm
  have hu : (0:ℝ) < (k*m).choose k := Nat.cast_pos.mpr (Nat.choose_pos hp)
  have hid (X : Point n) (hx : X ∈ sets n (k*m)) :
      Real.exp (-z * missing R X) = weight R (tilt k m z) m X := by
    rw [weight,density,mem_sets.mp hx,tilt]
    congr 1
    field_simp
  rw [sum_congr rfl hid]
  exact region_blocks R hb hd hR m

theorem clash (hk : 2 ≤ k) (hn : k ≤ n) (hm : 0 < m) (hz : 0 ≤ z)
    (ht : 0 < θ) (hh : Balanced H ⌊1/θ⌋₊ θ) (hd : D ⊆ H)
    (htk : thick (k*m) C D)
    (hd₀ : 0 ≤ d) (hr : ((region (tint z) θ D).card:ℝ) ≤ d * n.choose k) :
    price C (k*m) ≤ (d + Real.exp (-tilt k m z))^m + errorFactor k (k*m) * θ := by
  let p := k*m
  let R := region (tint z) θ D
  have hp : k ≤ p := Nat.le_mul_of_pos_right k hm
  have hcnt : ((layer p D).card:ℝ) ≤ mass p k (paint R z) +
      n.choose (p-k) * (2 * θ * n.choose k) := by
    rw [← bit_count]
    exact mass_le hk hp _ _ (fun U _ => bit_le D U)
      (fun U _ => paint_le R hz U) (fun _ hq => controlled hn ht hh hd hq)
  have he : (n.choose (p-k):ℝ) * n.choose k ≤ (n:ℝ)^p := by
    have hi := Nat.mul_le_mul (Nat.choose_le_pow n (p-k)) (Nat.choose_le_pow n k)
    rw [← pow_add, Nat.sub_add_cancel hp] at hi
    exact_mod_cast hi
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^p by positivity)
  have hcast : price C (k*m) = price C (p:ℝ) := by simp [p]
  rw [hcast,add_mul]
  refine le_trans htk (le_trans (mul_le_mul_of_nonneg_left hcnt (by positivity)) ?_)
  rw [mul_add]
  apply add_le_add
  · rw [mul_comm _ ((n:ℝ)^p)]
    exact paint_bound hm hz hd₀ hr
  · calc
      _ = (errorFactor k p * θ) * ((n.choose (p-k):ℝ)*n.choose k) := by
        unfold errorFactor
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by unfold errorFactor; positivity)

theorem tilt_large (hk : 2 ≤ k) (hm : 0 < m) (hz : 0 < z) :
    z / (k.factorial:ℝ) * m ≤ tilt k m z := by
  have hu : m ≤ k*m+1-k := by
    have h := Nat.mul_le_mul_left (m-1) (show 1 ≤ k by omega)
    rw [Nat.mul_one,Nat.sub_mul,one_mul,mul_comm m k] at h
    have hh : k ≤ k*m := Nat.le_mul_of_pos_right k hm
    omega
  have hp : (m:ℝ)^2 ≤ (k.factorial:ℝ) * (k*m).choose k := by
    have h := (Nat.pow_le_pow_right hm hk).trans
      ((Nat.pow_le_pow_left hu k).trans (Nat.pow_sub_le_descFactorial (k*m) k))
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact_mod_cast h
  unfold tilt
  have hf : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hp hz.le]

def Cut (k m : ℕ) (C d z θ : ℝ) : Prop :=
  (d + Real.exp (-tilt k m z))^m + errorFactor k (k*m) * θ < price C (k*m)

theorem choose_cut (hk : 2 ≤ k) (hz : 0 < z)
    (hd : 0 ≤ d) (hd' : d < Real.exp (-(k:ℝ)*C)) :
    ∃ m : ℕ, 0 < m ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ z/2 ∧ Cut k m C d z θ := by
  have ht := (Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
      (show 0 < z/(k.factorial:ℝ) by positivity))).inv_tendsto_atTop
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually_lt_const (sub_pos.mpr hd'))).exists
  have hc : d + Real.exp (-tilt k m z) < Real.exp (-(k:ℝ)*C) := by
    have hu : Real.exp (-(z/(k.factorial:ℝ)*m)) < Real.exp (-(k:ℝ)*C) - d := by
      rw [Real.exp_neg]; exact h
    have hw := Real.exp_le_exp.mpr (neg_le_neg (tilt_large hk hm hz))
    linarith
  have hs : (d + Real.exp (-tilt k m z))^m < price C (k*m) := by
    apply (pow_lt_pow_left₀ hc (by positivity) hm.ne').trans_eq
    rw [← Real.exp_nat_mul,price]
    congr 1
    ring
  have hf : 0 < errorFactor k (k*m) := by unfold errorFactor; positivity
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (lt_min (show 0 < z/2 by positivity)
    (div_pos (sub_pos.mpr hs) hf))
  refine ⟨m,hm,θ,hθ,(lt_min_iff.mp hθ').1.le,?_⟩
  unfold Cut
  have hu := (lt_div_iff₀ hf).mp (lt_min_iff.mp hθ').2
  linarith

theorem decode (hk : 2 ≤ k) (hn : k ≤ n) (hm : 0 < m)
    (ht : 0 < θ) (htz : θ ≤ z/2)
    (cut : Cut k m C (max 0 (d-ε/4)) z θ)
    (hh : Balanced H ⌊1/θ⌋₊ θ) (hd : D ⊆ H)
    (hth : thick (k*m) C D) :
    decodes (region (tint z) θ) (quota d ε (n.choose k)) (allowance z (n.choose k)) D H := by
  refine ⟨hd, Nat.ceil_le.mpr ?_, accurate hn ht htz hh hd⟩
  by_contra! h
  have hR := h.le.trans (mul_le_mul_of_nonneg_right
    (le_max_right (0:ℝ) (d-ε/4)) (Nat.cast_nonneg (n.choose k) (α:=ℝ)))
  exact cut.not_ge (clash hk hn hm (by linarith) ht hh hd hth (le_max_left _ _) hR)

end
end Typical.Face
