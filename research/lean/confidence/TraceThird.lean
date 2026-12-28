import TraceRare
import TraceSixteen

/-!
# An omission row above one third in every focused obstruction
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

theorem Failure.above_third (a : Failure W w f T J m) (ho : ∀ i, Pure H W w T (f i)) :
    ∃ v ∈ living W f J, J.card < 3 * (omissions f J v).card := by
  by_contra! hn
  have hh : rareRows W f J (J.card / 3) := by
    intro v hv
    have := hn v hv
    omega
  obtain ⟨v,hv,hv'⟩ := a.above_quarter
  have hp := (mem_filter.mp hv).2
  have hx : extra W w f J (omissions f J v) < 2 :=
    lt_of_not_ge fun he => hv'.not_ge (a.quarter_of_two hp he).le
  have ht : ((omissions f J v).card : ℝ) ≤ ↑(J.card / 3 : ℕ) := by exact_mod_cast hh v hv
  have hs : 3 * (↑(J.card / 3 : ℕ) : ℝ) ≤ J.card := by
    exact_mod_cast show 3 * (J.card / 3) ≤ J.card by omega
  have hl : (0:ℝ) < ↑(J.card / 3 : ℕ) :=
    lt_of_lt_of_le (by exact_mod_cast card_pos.mpr hp.ne) ht
  linarith only [mul_lt_mul_of_pos_right hx hl,ht,hs,hh.pool a.fam ho hp]

theorem rareRows.five (h : rareRows W f J 5) (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i)) :
    J.card ≤ 2^⌊left W w f T J⌋₊ := by
  by_contra! hn
  obtain ⟨_,_,P,hs,a,_⟩ := (of_optima hw hr hc hf ho).focus (Nat.lt_floor_add_one _) hn
  obtain ⟨v,hv,he⟩ := a.above_third ho
  have := a.seventeen hw hr hc ho
  have := h.restrict hs v hv
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
