import WalkAtoms

/-!
# Atoms below and above the polynomial exponent
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
namespace Single
variable {j : ℕ} {M R : ℕ → ℕ}

theorem no_atom (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => level (M n) (R n)) atTop (𝓝 c)) (hj : (j:ℝ) < c) :
    Tendsto (fun n => (R n:ℝ) * rare (M n) j) atTop (𝓝 0) := by
  have ht := (h.sub_const (j:ℝ)).pos_mul_atTop (sub_pos.mpr hj)
    (tendsto_log_atTop.comp (mlimit hm))
  have he := tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hy : Tendsto (fun n => exp 1 * exp (-((level (M n) (R n) - j)*log (M n))))
      atTop (𝓝 0) := by simpa only [mul_zero,Function.comp_def] using he.const_mul (exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (rare_bounds _ _).1
  filter_upwards [hm.eventually_gt_atTop 1,hr.eventually_gt_atTop 0] with n hn hk
  rw [←exp_add,sub_mul,levels hn]
  exact (upper_mass (by omega : 0 < M n) hk j).trans_eq (by congr 1;ring)

theorem many_atoms (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => level (M n) (R n)) atTop (𝓝 c)) (hj : c < (j:ℝ)) :
    ∀ᶠ n in atTop, 2*log (M n) ≤ (R n:ℝ)*rare (M n) j := by
  obtain ⟨b,hb,hj'⟩ := exists_between hj
  have hd := sub_pos.mpr hj'
  have ht := (tendsto_exp_div_pow_atTop 1).comp
    ((tendsto_log_atTop.comp (mlimit hm)).const_mul_atTop hd)
  filter_upwards [hm.eventually_gt_atTop 1,hr.eventually_gt_atTop 0,hm.eventually_ge_atTop (2*j),
    h.eventually_le_const hb,ht.eventually_ge_atTop (2*Gates.divisor j / (j-b))]
    with n hn hk hs hl hh
  have hp := log_pos (show (1:ℝ) < M n by exact_mod_cast hn)
  change 2*Gates.divisor j / (j-b) ≤ exp ((j-b)*log (M n))/((j-b)*log (M n))^1 at hh
  rw [pow_one,le_div_iff₀ (by positivity)] at hh
  have hh' : Gates.divisor j * (2*log (M n)) ≤ exp ((j-b)*log (M n)) :=
    le_trans (le_of_eq (by field_simp)) hh
  have hh'' := mul_le_mul_of_nonneg_right hl hp.le
  rw [levels hn] at hh''
  exact le_of_mul_le_mul_left
    (hh'.trans ((exp_le_exp.mpr (by linarith only [hh''])).trans
      (lower_mass (by omega : 0 < M n) hk hs))) (Gates.divisor_pos _)

end Single

end
end Flagship.Containers.Routing.Half.Walk
