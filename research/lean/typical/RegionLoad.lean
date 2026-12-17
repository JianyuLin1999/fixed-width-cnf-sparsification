import Heavy

/-!
# Counting sets nearly contained in a fixed region
-/
namespace Typical.Packing
open Finset Blocks Extensions Signal Induced Filter
open scoped Classical Topology
noncomputable section
variable {k n j l : ℕ} {R : Graph n k} {f x d A C γ : ℝ}

def localSets (R : Graph n k) (j : ℕ) (x : ℝ) :=
  (sets n j).filter fun X => density R X ≤ x

theorem local_card (hf : 0 ≤ f) (hd : 0 ≤ d) (hc : (R.card:ℝ) ≤ d*n.choose k)
    (l : ℕ) (x : ℝ) :
    ((k*l).factorial:ℝ) * (localSets R (k*l) x).card ≤
      (n:ℝ)^(k*l) * (Real.exp (f*x)*(d+Real.exp (-f)))^l := by
  let T := localSets R (k*l) x
  have hw (X) (hx : X ∈ T) : 1 ≤ Real.exp (f*x)^l * weight R f l X := by
    rw [weight,← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
    have hh : density R X ≤ x := (mem_filter.mp hx).2
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ f*l by positivity)]
  have he := sum_le_sum hw
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at he
  apply (mul_le_mul_of_nonneg_left he (fact_pos _).le).trans
  rw [mul_left_comm]
  have hl : T ⊆ sets n (k*l) := filter_subset _ _
  have hs := sum_le_sum_of_subset_of_nonneg (f:=weight R f l) hl
    (fun _ _ _ => (weight_pos _ _ _ _).le)
  apply (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hs (fact_pos _).le).trans
    (region_blocks R hf hd hc l)) (by positivity : 0 ≤ Real.exp (f*x)^l)).trans_eq
  rw [mul_pow _ _ l,mul_left_comm]

theorem local_load (hk : 0 < k) (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hc : (R.card:ℝ) ≤ d*n.choose k) (l : ℕ)
    (hx : Real.exp (f*x)*(d+Real.exp (-f)) ≤ Real.exp (-C*k)) :
    load (localSets R (k*l) x) (edges n k) ≤
      price C ((k*l:ℕ):ℝ) * ideal n k 0 (k*l) := by
  have he (X) (hX : X ∈ localSets R (k*l) x) :
      1/(2:ℝ)^(edges n k X).card = 1/(2:ℝ)^((k*l).choose k) := by
    rw [edges_card,mem_sets.mp (mem_filter.mp hX).1]
  have hh := (local_card hf hd hc l x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx l)
      (show 0 ≤ (n:ℝ)^(k*l) by positivity))
  rw [← Real.exp_nat_mul] at hh
  rw [load,sum_congr rfl he,sum_const,nsmul_eq_mul,ideal,volume_root hk,price,Nat.cast_mul,
    show -(C*((k:ℝ)*l)) = (l:ℝ)*(-C*k) by ring]
  have ht := fact_pos (k*l)
  field_simp
  rw [show (l:ℝ)*(-C*k) = -(l*C*k) by ring] at hh
  linarith

theorem choose_inside (k : ℕ) (hc : d < Real.exp (-C*k)) :
    ∃ f u : ℝ, 0 < f ∧ 0 < u ∧ u < 1/4 ∧
      Real.exp (f*(4*u))*(d+Real.exp (-f)) ≤ Real.exp (-C*k) := by
  obtain ⟨f,hf,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (sub_pos.mpr hc))).exists
  have hh : d+Real.exp (-f) < Real.exp (-C*k) := by linarith
  have h₀ : Continuous (fun u : ℝ => Real.exp (f*(4*u))*(d+Real.exp (-f))) := by fun_prop
  have h₁ : ∀ᶠ u in 𝓝[>] (0:ℝ),
      Real.exp (f*(4*u))*(d+Real.exp (-f)) < Real.exp (-C*k) :=
    (h₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using hh)
  have h₂ : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u,hu,hx,hy⟩ := (h₂.and (((eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono
    nhdsWithin_le_nhds).and h₁)).exists
  exact ⟨f,u,hf,hu,hx,hy.le⟩

end
end Typical.Packing
