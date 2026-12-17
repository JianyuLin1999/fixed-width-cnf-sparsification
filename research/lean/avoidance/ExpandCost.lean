import ExpandWindow

/-!
# The cost of the residue averaged over the output sample
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

/-- A linear bound on the price of blocked vertices throughout an auxiliary downset. -/
def Sparse (K : Graph V) (W : Finset V) (b c q : ℝ) : Prop :=
  ∀ T ⊆ W, Legal K T → q * (blocked K W T).card ≤ b+c*T.card

theorem estimate (hq : 0 ≤ q) (ha : 0 ≤ a) (hr : ranked H W k)
    (hm : j*(m-1) ≤ k) (hx : 2*(q*(blocked K W (P ∪ Y)).card) ≤ 2^j*k) :
    ∑ u ∈ book K H W P Y m, a^Y.card * ((1/16:ℝ)^k * q^u.1.card) ≤
    (1/2:ℝ)^k * (a^Y.card * (q*(blocked K W (P ∪ Y)).card)) := by
  let N := blocked K W (P ∪ Y)
  rw [book,sum_sigma]
  calc
    _ ≤ ∑ T ∈ labels N m, (a^Y.card * ((1/16:ℝ)^k * 2^k)) * q^T.card := by
      refine sum_le_sum fun T _ => ?_
      dsimp only
      rw [sum_const,nsmul_eq_mul,card_powerset]
      push_cast
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (found_size (fun E he => (hr E he).2.2) _)) (by positivity :
            0 ≤ a^Y.card * ((1/16:ℝ)^k * q^T.card))).trans_eq ?_
      ring
    _ ≤ (a^Y.card * ((1/16:ℝ)^k * 2^k)) * (4^k * (q*N.card)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (lengths hq hm hx) (by positivity)
    _ = _ := by
      rw [show (1/2:ℝ) = (1/16)*2*4 by norm_num,mul_pow,mul_pow]
      unfold N;ring

theorem local_bound (hc : 0 ≤ c) (hn : Sparse K W b c q) (hp : P ⊆ W)
    (hy : Y ∈ pool K W P) : q*(blocked K W (P ∪ Y)).card ≤ b+c*(P.card+Y.card : ℝ) := by
  obtain ⟨hy',hl⟩ := mem_filter.mp hy
  refine (hn _ (union_subset hp (mem_powerset.mp hy')) hl).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by exact_mod_cast card_union_le P Y) hc)

theorem average (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hn : Sparse K W b c q) (hp : P ⊆ W) :
    ∑ Y ∈ pool K W P, a^Y.card * (q*(blocked K W (P ∪ Y)).card) ≤
    (b+c*(P.card+a*W.card))*(∑ Y ∈ pool K W P, a^Y.card) := by
  calc
    _ ≤ ∑ Y ∈ pool K W P, ((b+c*P.card)*a^Y.card + c*(a^Y.card * Y.card)) := by
      refine sum_le_sum fun Y hy => (mul_le_mul_of_nonneg_left
        (local_bound hc hn hp hy) (pow_nonneg ha _)).trans_eq ?_
      ring
    _ ≤ (b+c*P.card)*(∑ Y ∈ pool K W P, a^Y.card) +
        c*(a*W.card*(∑ Y ∈ pool K W P, a^Y.card)) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (moment ha K W P) hc)
    _ = _ := by ring

end
end Flagship.Containers.Routing.Expansion
