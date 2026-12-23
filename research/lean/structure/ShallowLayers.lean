import ShallowEnvelope

/-!
# An exponential bound per size suffices inside each edge
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


def layer (H : Graph V) (C : Finset V) (k : ℕ) :=
  (view H C).filter fun T => T.card = k

/-- The estimate is only required on subsets of a single edge. -/
def Growth (H : Graph V) (D : ℝ) :=
  ∀ E ∈ H, ∀ C ⊆ E, ∀ k : ℕ,
    ((layer H C (k+1)).card : ℝ) ≤ C.card * D^k

theorem by_size (H : Graph V) (C : Finset V) (f : ℕ → ℝ) (n : ℕ) (hC : C.card ≤ n) :
    (∑ T ∈ view H C, f (T.card-1)) =
    ∑ k ∈ range n, ((layer H C (k+1)).card : ℝ) * f k := by
  have hs (k : ℕ) : ((layer H C (k+1)).card : ℝ) * f k =
      ∑ T ∈ view H C, if k = T.card-1 then f k else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have he : (view H C).filter (fun T => k = T.card-1) = layer H C (k+1) := by
      ext T
      simp only [mem_filter,layer]
      by_cases ht : T ∈ view H C
      · have h := card_pos.mpr (mem_view.mp ht).1
        simp only [ht,true_and]
        omega
      simp [ht]
    rw [he]
  simp_rw [hs]
  rw [sum_comm]
  refine sum_congr rfl fun T ht => ?_
  have hm : T.card-1 ∈ range n := by
    have h := card_pos.mpr (mem_view.mp ht).1
    have h' := card_le_card (inside ht)
    rw [mem_range]
    omega
  rw [sum_ite_eq' _ (T.card-1),if_pos hm]

theorem polynomial (H : Graph V) (C : Finset V) (y : ℝ) :
    (∑ T ∈ view H C, y^(T.card-1)) =
    ∑ k ∈ range C.card, ((layer H C (k+1)).card : ℝ) * y^k :=
  by_size H C (fun k => y^k) C.card le_rfl

theorem geometric (hx : 0 ≤ x) (n : ℕ) :
    (1-x)*(∑ k ∈ range n, x^k) ≤ 1 := by
  have h := geom_sum_mul x n
  linarith [pow_nonneg hx n]

theorem series (hg : Growth H D) (he : E ∈ H) (hs : C ⊆ E)
    (hy : 0 ≤ y) (hx : 0 ≤ x) (hx' : x < 1) (hu : 0 ≤ D) (hc : D*y ≤ x) :
    (∑ T ∈ view H C, y^(T.card-1)) ≤ (C.card : ℝ) / (1-x) := by
  rw [polynomial]
  have h (k : ℕ) :
      ((layer H C (k+1)).card : ℝ)*y^k ≤ C.card*x^k := by
    refine (mul_le_mul_of_nonneg_right (hg E he C hs k) (pow_nonneg hy k)).trans ?_
    rw [mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) (by positivity)
  refine (sum_le_sum (fun k _ => h k)).trans ?_
  rw [←mul_sum,le_div_iff₀ (sub_pos.mpr hx'),mul_assoc,mul_comm _ (1-x)]
  exact (mul_le_mul_of_nonneg_left (geometric hx C.card) (by positivity)).trans_eq (mul_one _)

end
end Flagship.Containers.Routing.Traces
