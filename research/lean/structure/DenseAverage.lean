import DenseFraction

/-!
# Selecting a new edge using exponential weights
-/
namespace Flagship.Containers.Routing.Cross.Dense
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A : Graph V} {S W E F U Z : Finset V} {u v : V}
variable {k m i l r t n d : ℕ} {q p a b : ℝ}


def mass (H : Graph V) (S : Finset V) : ℝ := Real.exp (-((induced H S).card:ℝ))

def potential (H : Graph V) (W : Finset V) := ∑ S ∈ large W, mass H S

def score (H : Graph V) (W E : Finset V) := ∑ S ∈ large W, if E ⊆ S then mass H S else 0

theorem aggregate (H : Graph V) (W : Finset V) (k : ℕ) :
    ∑ E ∈ usable H k W, score H W E =
    ∑ S ∈ large W, (usable H k S).card * mass H S := by
  unfold score
  rw [sum_comm]
  apply sum_congr rfl
  intro S hs
  have hw := mem_powerset.mp (mem_filter.mp hs).1
  have h : (usable H k W).filter (· ⊆ S) = usable H k S := by
    ext E
    simp only [usable,mem_filter,mem_powersetCard]
    exact ⟨fun ⟨⟨⟨_,he⟩,ha⟩,hs⟩ => ⟨⟨hs,he⟩,ha⟩,fun ⟨⟨hs,he⟩,ha⟩ =>
      ⟨⟨⟨hs.trans hw,he⟩,ha⟩,hs⟩⟩
  rw [←sum_filter,h,sum_const,nsmul_eq_mul]

theorem best (hk : 2 ≤ k) (hs : space k t W.card)
    (hm : H.card ≤ t*W.card) (hc : ∀ E ∈ H, E.card = k) :
    ∃ E ∈ usable H k W, potential H W ≤ 2*(divisor k:ℝ)*score H W E := by
  obtain ⟨E,he,hmax⟩ := exists_max_image (usable H k W) (score H W) (plenty hk hs hm hc)
  refine ⟨E,he,?_⟩
  have he' : 0 < ((usable H k W).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨E,he⟩
  have hma : ∑ X ∈ usable H k W, score H W X ≤
      (usable H k W).card * score H W E := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum hmax
  rw [aggregate] at hma
  apply le_of_mul_le_mul_left _ he'
  rw [mul_left_comm,potential,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hma (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  have hu : (usable H k W).card ≤ W.card^k := by
    apply (card_filter_le ..).trans
    rw [card_powersetCard]
    exact Nat.choose_le_pow ..
  have he'' : ((usable H k W).card:ℝ) ≤ 2*(divisor k:ℝ)*(usable H k S).card := by
    exact_mod_cast hu.trans (enough hk hs hm hc hS)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right he'' (Real.exp_pos _).le

end
end Flagship.Containers.Routing.Cross.Dense
