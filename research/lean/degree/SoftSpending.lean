import SoftMany

/-!
# The sum of the edge prices on the high-rate part
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}
variable {J : Type} {I : Finset J} {o : J → Offer V}

def reached (n : ℕ) (H : Graph V) (I : Finset J) (o : J → Offer V) :=
  H.filter fun E => 1/(n:ℝ) ≤ paid I o E

theorem fast_total (hv : ∀ j ∈ I, (o j).valid H W q) (hb : Based H W)
    (ht : Twin H) (hq : 0 < q) (hs : ∀ j ∈ I, 1 < (o j).rate) :
    ∑ E ∈ H, q^E.card*paid I o E ≤ budget I o * (2*q*W.card) := by
  simp only [paid,mul_sum]
  rw [sum_comm,budget,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [entry_sum (hv j hj)]
  exact Offer.high (hv j hj) hb ht hq (hs j hj)

theorem fast_reached (hv : ∀ j ∈ I, (o j).valid H W q) (hb : Based H W)
    (ht : Twin H) (hq : 0 < q) (hs : ∀ j ∈ I, 1 < (o j).rate)
    (hn : 0 < n) (hd : budget I o + 2 < n) :
    bill q (reached n H I o) ≤ (↑(2*n^2:ℕ):ℝ)*(q*W.card) := by
  have hh (E) : 0 ≤ paid I o E := by
    refine sum_nonneg fun j hj => ?_
    have h := hv j hj
    exact mul_nonneg (mul_nonneg h.2.1 h.2.2.1.le) (show 0 ≤ flag _ _ by
      unfold flag;split <;> norm_num)
  have h₁ : bill q (reached n H I o) / n ≤ ∑ E ∈ H, q^E.card*paid I o E := by
    rw [bill_sum,sum_div]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=reached n H I o)
      (filter_subset ..) (fun _ _ _ => mul_nonneg (by positivity) (hh _)))
    refine sum_le_sum fun E he => ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp he).2 (by positivity)
  have h₂ := h₁.trans (fast_total hv hb ht hq hs)
  have h₃ : budget I o ≤ n := by linarith
  have h₄ := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp
    (h₂.trans (mul_le_mul_of_nonneg_right h₃ (by positivity)))
  exact h₄.trans_eq (by push_cast; ring)

end
end Flagship.Containers.Routing.Soft.Families
