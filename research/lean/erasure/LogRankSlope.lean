import LogRankContract

/-!
# The exact linear term at rank one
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

theorem Trial.sharp (ht : Trial W P p K f) :
    (3*p/4-P/8)*ent W p f ≤ p*action W P p K f := by
  have tl := ht.times
  have hp := tl.hp
  have h₀ : 0 < P/16/p := div_pos (by linarith [tl.pos]) hp
  have h₁ : P/16/p < 1 := by rw [div_lt_iff₀ hp]; linarith [tl.lo,tl.pos]
  have hu := (ent_inside (ht.prob.proj h₀ h₁) ht.ideal
    (ht.inside.proj ht.ideal ht.prob h₁)).trans (ent_rate ht.prob h₀ h₁)
  rw [mul_div_cancel₀ _ hp.ne',div_mul_eq_mul_div,le_div_iff₀ hp] at hu
  have he := mul_le_mul_of_nonneg_left (ent_proj ht.prob e_pos le_rfl) hp.le
  unfold action
  linarith only [hu,he]

theorem base_rate (ht : Trial W P p K f) (hr : ranked H W 1)
    (hh : ∀ X ∈ K, Legal H X) (hq : 0 < q) (hx : Heavy q x H) :
    (3*p/4-P/8)*x ≤ q*action W P p K f := by
  let S := boundary W K ∅
  have hu : p*S.card ≤ ent W p f := by
    apply missing_cost ht.prob (filter_subset _ _)
    intro X hx h
    refine disjoint_left.mpr fun i hi hv => ?_
    exact (mem_filter.mp hi).2 (ht.ideal.lower (singleton_subset_iff.mpr hv) (ht.inside _ hx h))
  have hb := hx H (own_cover (fun E he => (hr E he).1))
  have hc : bill q H ≤ q * (S.card:ℝ) := by
    rw [←pins_price,bill_sum,bill_sum]
    exact sum_le_sum_of_subset_of_nonneg (singletons hr hh) (fun _ _ _ => pow_nonneg hq.le _)
  have hl : 0 ≤ 3*p/4-P/8 := by linarith [ht.times.lo,ht.times.pos]
  have he : (3*p/4-P/8)*(S.card:ℝ) ≤ action W P p K f := by
    apply le_of_mul_le_mul_left _ ht.times.hp
    linarith only [ht.sharp,mul_le_mul_of_nonneg_left hu hl]
  linarith only [mul_le_mul_of_nonneg_left (hb.trans hc) hl,
    mul_le_mul_of_nonneg_left he hq.le]

end
end Flagship.Containers.Routing.Erasure
