import SoftOffer

/-!
# The rates at most one on a small-mass distribution
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

def cap (n : ℕ) := odds 1 / (1/(n:ℝ))

theorem cap_nn (n : ℕ) : 0 ≤ cap n :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by norm_num))) (by positivity)

theorem cap_bounds (n : ℕ) : (n:ℝ) ≤ cap n ∧ cap n ≤ 2*n := by
  rw [cap,one_div,div_inv_eq_mul,odds]
  constructor
  · exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp 1])
  · exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (Nat.cast_nonneg _)

theorem Offer.slow {o : Offer V} (h : o.valid H W q)
    (hb : Based H W) (ht : Twin H) (hq : 0 < q) (ho : o.rate ≤ 1)
    (hn : 0 < n) {μ : Average A} (hr : Rare μ q (cap n) n) :
    (n:ℝ)*μ.eval o.value ≤ (1+1/(n:ℝ))*o.cost := by
  have h₁ := Offer.sub h hb
  obtain ⟨hs,hc,hp,he⟩ := h
  have h₂ : (n:ℝ)*o.rate*μ.eval (flag o.part) ≤ 1+1/(n:ℝ) := by
    by_cases h₀ : 1/(n:ℝ) ≤ o.rate
    · obtain ⟨x,a,c,hx,hx',ha,ha',hc,hpass⟩ := he
      have hh : Certified o.part W q (1/(n:ℝ)) :=
        ⟨x,a,c,hx,hx',ha,ha',h₀.trans hc,hpass⟩
      have hl := hh.limited h₁ (ht.sub hs) hq (by positivity)
      have hm := hr (A ∩ o.part) inter_subset_left (hl.sub inter_subset_right)
      have h' := μ.mono (f:=flag o.part) (g:=flag (A ∩ o.part)) (fun E hE => by simp [flag,hE])
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans hm) hp.le).trans
          ((mul_le_of_le_one_right (by have := cap_nn n;positivity) ho).trans
            (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
              (le_add_of_nonneg_of_le (by norm_num) (cap_bounds n).1))))
    have hh := (μ.mono (g:=fun _ => 1) (fun E _ => flag_le o.part E)).trans_eq μ.one
    have h₃ := (lt_div_iff₀' (by positivity : (0:ℝ) < n)).mp (lt_of_not_ge h₀)
    exact (mul_le_of_le_one_right (by positivity) hh).trans (h₃.le.trans (le_add_of_nonneg_right (by positivity)))
  have heq : o.value = o.weight • flag o.part := rfl
  rw [heq,map_smul,smul_eq_mul,weight]
  exact (show _ = (n*o.rate*μ.eval (flag o.part))*o.cost by ring).trans_le
    (mul_le_mul_of_nonneg_right h₂ hc)

end
end Flagship.Containers.Routing.Soft.Families
