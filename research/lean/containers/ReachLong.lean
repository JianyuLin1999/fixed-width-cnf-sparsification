import ReachInduct

/-!
# Direct payment for the tail above the rank cutoff
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}


namespace Reach



theorem small_power (ht : 65536*q ≤ t) (ht₀ : 0 ≤ t) (ht' : t ≤ 1)
    (hq : 0 ≤ q) (hk : 2 ≤ k) :
    t * q^k * (16 * 16^k) ≤ q * (1/2:ℝ)^k * chance t^k := by
  have hv := chance_half ht₀ ht'
  have hn := chance_nn ht₀
  induction k, hk using Nat.le_induction with
  | base =>
    have h := mul_le_mul hv (show 32768*q ≤ chance t by linarith)
      (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h hq]
  | succ k _ ih =>
    rw [pow_succ,pow_succ,pow_succ,pow_succ]
    have h := mul_le_mul ih (show 16*q ≤ 1/2*chance t by linarith)
      (by positivity) (by positivity)
    linarith

theorem long_level (ht : 65536*q ≤ t) (ht₀ : 0 ≤ t) (ht' : t ≤ 1) (hq : 0 ≤ q)
    (hb : Based H W) (hn : Near H L) (hk : 2 ≤ k) (hl : L*t ≤ k)
    (ha : A ⊆ H) (hs : ∀ E ∈ A, E.card = k) :
    t * bill q A ≤ (1/2:ℝ)^k * (q * D H W t ∅) := by
  have hv : chance t ≤ t := by unfold chance; linarith [Real.add_one_le_exp (-t)]
  have h := near_pack ht₀ hb.empty_ok (le_rfl : (1:ℝ) ≤ 1)
    (hn.down (A:=A) fun E he => ⟨E,ha he,Subset.rfl⟩)
    (show L*chance t ≤ (k:ℝ)*1 by
      rw [mul_one]
      exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans hl)
    (fun E he => ⟨(hb E (ha he)).2,hs E he⟩)
    (fun E he => by
      have hz : ¬ Legal H (∅ ∪ E) := fun he' => he' E (ha he) subset_union_right
      rw [Z_zero hz]
      exact mul_nonneg (by norm_num) (Z_nonneg ht₀ H W ∅))
  rw [mul_one] at h
  have hp := small_power ht ht₀ ht' hq hk
  rw [bill_sum,sum_congr rfl (fun E he => congrArg (q^·) (hs E he)),sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 16 * 16^k)
  linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) A.card),
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ q*(1/2:ℝ)^k)]

theorem long_bill (ht : 65536*q ≤ t) (ht₀ : 0 ≤ t) (ht' : t ≤ 1) (hq : 0 ≤ q)
    (hr : ranked H W r) (hn : Near H L) (ha : A ⊆ H)
    (hl : ∀ E ∈ A, 2 ≤ E.card ∧ L*t ≤ E.card) :
    t * bill q A ≤ q * D H W t ∅ := by
  have hd := D_nn ht₀ hr.base.empty_ok W
  rw [bill_sum,bySize (s:=r) (fun F hf => ⟨(hr F (ha hf)).1,(hr F (ha hf)).2.2⟩),mul_sum]
  refine le_trans (b:=∑ i ∈ range r, (1/2:ℝ)^(i+1)*(q*D H W t ∅))
    (sum_le_sum fun i _ => ?_) ?_
  · let B := {F ∈ A | F.card = i+1}
    change t * (∑ E ∈ B, q^E.card) ≤ _
    rcases B.eq_empty_or_nonempty with he|⟨E,he⟩
    · rw [he,sum_empty,mul_zero];positivity
    obtain ⟨hf,hk⟩ := mem_filter.mp he
    obtain ⟨hk',hu⟩ := hl E hf
    rw [hk] at hk' hu
    rw [←bill_sum]
    exact long_level ht ht₀ ht' hq hr.base hn hk' hu ((filter_subset _ _).trans ha)
      fun _ hf => (mem_filter.mp hf).2
  rw [←sum_mul]
  exact mul_le_of_le_one_left (by positivity) (by linarith [geom (by norm_num : (0:ℝ) ≤ 1/2) le_rfl r])


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
