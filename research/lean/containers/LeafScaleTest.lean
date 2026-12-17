import LeafMatching

/-!
# The price multiplier cannot be taken arbitrarily small without a penalty
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}

theorem gain (hu : (1/2:ℝ)^h ≤ n.choose h * p^h) (hp : 0 ≤ p) :
    (h:ℝ) ≤ 8*(n:ℝ)*p := by
  have hn : h ≤ n := by
    by_contra! hl
    rw [Nat.choose_eq_zero_of_lt hl,Nat.cast_zero,zero_mul] at hu
    exact (by positivity : 0 < (1/2:ℝ)^h).not_ge hu
  have hw : Real.exp (h*Real.log 2) ≤ Real.exp (n*(4*p)) := by
    calc
      _ = (4:ℝ)^h*(1/2:ℝ)^h := by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num),←mul_pow]
        norm_num
      _ ≤ (4:ℝ)^h*(n.choose h * p^h) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (4*p)^h*1^(n-h)*(n.choose h : ℝ) := by rw [mul_pow]; ring
      _ ≤ (4*p+1)^n := by
        rw [add_pow]
        apply single_le_sum
          (f := fun k => (4*p)^k * 1^(n-k) * (n.choose k : ℝ))
        · exact fun _ _ => by positivity
        · exact mem_range.mpr (Nat.lt_succ_of_le hn)
      _ ≤ _ := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  rw [Real.exp_le_exp] at hw
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by linarith
    [Real.log_two_gt_d9]) (show (0:ℝ) ≤ h by positivity)]

theorem scale (hd : 0 < d) (hu : UniformSupply r k b d)
    (hs : 0 < s) (hsr : s ≤ r) :
    1 ≤ 8*b*d^s := by
  obtain ⟨x,t,ht,h⟩ := hu
  let q := min (t/2) 1
  have hq : 0 < q := by unfold q; positivity
  have hqt : q < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hqu : q ≤ 1 := min_le_right _ _
  obtain ⟨n,hn⟩ := exists_nat_gt (max (x/q^s) 0)
  have hx : x ≤ (n:ℝ)*q^s := ((div_lt_iff₀ (by positivity : 0 < q^s)).mp
    (max_lt_iff.mp hn).1).le
  have hn' : 0 < (n:ℝ) := (max_lt_iff.mp hn).2
  have hr : ranked (batches s n) univ r := by
    intro E he
    obtain ⟨ha,hb,hc⟩ := batches_level hs n _ he
    exact ⟨ha,hb,hc.trans hsr⟩
  obtain ⟨u,hu',hy,A,_,hc,ha⟩ := h _ hq hqt _ _ _ hr _ hx (by positivity)
    (batches_heavy hs n hq.le hqu)
  have hz := gain (batch_sum hs hu' hc ha (by positivity)) (by positivity)
  apply (mul_le_mul_iff_left₀ (show (0:ℝ)<u by positivity)).mp
  rw [one_mul]
  calc
    _ ≤ _ := hz
    _ = (8*d^s)*((n:ℝ)*q^s) := by rw [mul_pow]; ring
    _ ≤ (8*d^s)*(b*u) := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = _ := by ring

end
end Flagship.Containers.Routing.Leaves
