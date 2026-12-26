import SplitGridCosts

/-!
# Reducing a failure to a separated family with strict minority rows
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

/-- A reduced failure has the fewest labels needed at its level.
Each nonconstant row omits strictly fewer than half the labels. -/
structure ReducedFailure (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (T : ℝ) (J : Finset I) (m k : ℕ) : Prop where
  cost : left W w f T J ≤ m+1-1/(k:ℝ)
  labels : J.card = 2^m+1
  sep : Separated w f J
  rare : ∀ P, RowAt f J P → 2*P.card < J.card

theorem Family.reduce_failure (h : Family W w f T) (hk : 0 < k)
    (hu : left W w f T J ≤ m+1-1/(k:ℝ)) (hc : 2^m < J.card) :
    ∃ n ≤ m, ∃ R ⊆ J, ReducedFailure W w f T R n k := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  induction m generalizing J with
  | zero =>
    norm_num at hc hu
    obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp hc
    linarith [h.directed hn,h.directed_left hi hj,show 0 < (k:ℝ)⁻¹ by positivity]
  | succ m ih =>
    push_cast at hu
    by_cases he : ∃ P ⊆ J, left W w f T P ≤ m+1-1/(k:ℝ) ∧ 2^m < P.card
    · obtain ⟨P,hp,ht,hc⟩ := he
      obtain ⟨n,hn,R,hr,hh⟩ := ih ht hc
      exact ⟨n,Nat.le_succ_of_le hn,R,hr.trans hp,hh⟩
    push Not at he
    obtain ⟨R,hr,heq⟩ := exists_subset_card_eq (show 2^(m+1)+1 ≤ J.card from hc)
    have ht : left W w f T R ≤ left W w f T J := sub_le_sub_left (h.mono (core_anti hr)) _
    refine ⟨m+1,le_rfl,R,hr,⟨by push_cast; exact ht.trans hu,heq,?_,?_⟩⟩
    · by_contra hs
      unfold Separated at hs
      push Not at hs
      obtain ⟨i,hi,j,hj,hn,hl⟩ := hs
      obtain ⟨P,Q,hp,hq,_,_,ha,hb,hd⟩ := h.unit_split hi hj hn hl
      have hp' := he P (hp.1.trans hr) (by linarith)
      have hq' := he Q (hq.1.trans hr) (by linarith)
      rw [pow_succ] at heq
      omega
    intro P hp
    have hp' := he P (hp.sub.1.trans hr) (by linarith [h.price_drop hp])
    rw [pow_succ] at heq
    omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
