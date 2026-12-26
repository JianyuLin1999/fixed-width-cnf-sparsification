import LogRankConclusion

/-!
# Exact Bernoulli mass and cover price at rank at most one
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

def forbidden (H : Graph V) (W : Finset V) : Finset V :=
  W.filter fun i => {i} ∈ H

theorem as_pins (hr : ranked H W 1) : H = pins (forbidden H W) := by
  ext E
  constructor
  · intro he
    obtain ⟨⟨i,hi⟩,hw,hc⟩ := hr E he
    have hu : {i} = E := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (by simpa using hc)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hw hi,hu.symm ▸ he⟩,hu⟩
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hi).2

theorem pins_exact (S W : Finset V) (hs : S ⊆ W) (p : ℝ) :
    coin W p (okay (pins S)) = (1-p)^S.card := by
  have he : ∀ X : Finset V, Legal (pins S) X ↔ Disjoint S X := by
    intro X
    constructor
    · intro h
      exact disjoint_left.mpr fun i hi hx =>
        h _ (mem_image.mpr ⟨i,hi,rfl⟩) (singleton_subset_iff.mpr hx)
    · intro h E he hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact disjoint_left.mp h hi (singleton_subset_iff.mp hx)
  exact (avg_congr (W:=W) (f:=okay (pins S)) (g:=missing S)
    (fun X _ => by simp only [okay,he,missing]; split <;> rfl) p).trans (missing_avg hs p)

theorem pins_price (S : Finset V) (q : ℝ) :
    bill q (pins S) = q*S.card := by
  have hm : ∀ E ∈ pins S, q^E.card = q := by
    intro E he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    simp
  have hc : (pins S).card = S.card := card_image_of_injective _ (by simp [Injective])
  rw [bill_sum,sum_congr rfl hm,sum_const,nsmul_eq_mul,hc,mul_comm]

theorem pins_bound (hr : ranked H W 1) (hq : 0 < q)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : Heavy q x H) :
    coin W p (okay H) ≤ exp (-(p*x/q)) := by
  have hb := hx H (own_cover (fun E he => (hr E he).1))
  rw [as_pins hr,pins_price] at hb
  rw [as_pins hr,pins_exact (forbidden H W) W (filter_subset _ _)]
  have ht : 1-p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hp') ht _).trans ?_
  rw [←exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff,div_le_iff₀ hq]
  linarith only [mul_le_mul_of_nonneg_left hb hp]

end
end Flagship.Containers.Routing.Erasure
