import ShallowTest

/-!
# Sufficient and necessary differential rates for the pointwise test
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem admitted (hb : Based H W) (hg : LinearPairs H d) (hd : 0 < d)
    (hq : 0 < q) (ha : 144*d*q ≤ a) (hu : a ≤ 1) :
    Pass H W q a (1-error (d*q/a)) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hh : d*q/a ≤ 1/144 := by
    rw [div_le_div_iff₀ hp (by norm_num)]
    linarith
  have h₁ : 0 ≤ d*q/a := by positivity
  have h₂ : 0 ≤ 1-error (d*q/a) := by
    unfold error
    nlinarith
  intro Z _
  refine (mul_le_mul_of_nonneg_left (precise hb hg hd hq ha hu Z) h₂).trans ?_
  have ht := mul_nonneg (sq_nonneg (error (d*q/a)))
    (show 0 ≤ q*(core H Z).card by positivity)
  linarith only [ht]

theorem comparison (hb : Based H W) (ha : 0 < a) (hq : 0 < q)
    (hc : 0 < c) (h : Pass H W q a c) :
    c * (Half.τ q H / q) ≤ instant H W a := by
  have ht (Z) (hs : Z ⊆ W) :
      kernel H q (odds a) (core H Z) ≤ q/c*(core H Z).card := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
    exact h Z hs
  obtain ⟨G,hg,hm⟩ := local_price hb hq.le ha ht
  have hu := (Half.lower hb q G hg).trans hm
  rw [div_mul_eq_mul_div,le_div_iff₀ hc] at hu
  rw [←mul_div_assoc,div_le_iff₀ hq]
  linarith

theorem excluded (hd : 0 < d) (hq : 0 < q) (hu : q ≤ 1) (hm : 1 ≤ m*q)
    (ha : 0 < a) (hh : Pass (Example.fan (2*d+1) m) (Example.board (2*d+1) m) q a c) :
    c ≤ 1+d*q-d*q/(a+d*q) := by
  have hw : 0 < odds a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  apply optimize (by positivity) ha
  by_cases hc : 0 ≤ c
  · exact Example.required d hq hu hm hw hc
      (hh _ ((Example.rank (by omega) m) _ (show Example.root (2*d+1) ∈ Example.fan (2*d+1) m
        from mem_insert_self _ _)).2.1)
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (by positivity)).trans zero_le_one

end
end Flagship.Containers.Routing.Traces
