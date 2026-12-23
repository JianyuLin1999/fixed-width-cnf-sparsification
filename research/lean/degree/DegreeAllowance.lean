import DegreeTotal

/-!
# An edge-count criterion giving a total fingerprint bound
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Decision
variable {V : Type*} [DecidableEq V] {H G L : Graph V} {W B X S E T C A : Finset V}
variable {P : Finset V → Prop} {q a b δ K D : ℝ} {m : ℕ}

def Few (H : Graph V) (W : Finset V) (m : ℕ) : Prop :=
  (longEdges H m).card ≤ (4*m)^(m-1) * W.card

theorem Few.budget (hf : Few H W m) (hm : 0 < m) (hq : 0 < q)
    (ha : 4*(m:ℝ)*q ≤ 1) :
    q^m * (longEdges H m).card ≤ q * W.card := by
  have hn : ((longEdges H m).card:ℝ) ≤ (4*m:ℝ)^(m-1) * W.card := by
    unfold Few at hf
    exact_mod_cast hf
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ q^m)).trans ?_
  have hp : (4*(m:ℝ)*q)^(m-1) ≤ 1 := pow_le_one₀ (by positivity) ha
  rw [mul_pow] at hp
  conv_lhs => lhs;rw [show m = (m-1)+1 by omega,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ q*W.card by positivity)]

theorem Few.allowed (hf : Few H W m) (hm : 0 < m) (hq : 0 < q)
    (hd : 0 < δ) (ha : 4*(m:ℝ)*q ≤ 1) :
    allowance H m q δ W ≤ 16*m*q*W.card/δ := by
  have h : ((induced (longEdges H m) W).card:ℝ) ≤ (longEdges H m).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hs := (mul_le_mul_of_nonneg_left h (show 0 ≤ q^m by positivity)).trans
    (hf.budget hm hq ha)
  have ht : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [allowance_eq]
  field_simp
  linarith only [hs,mul_le_mul_of_nonneg_right ht (show 0 ≤ q*W.card by positivity)]

theorem few_maps (hb : Based H W) (hm : 0 < m) (hf : Few H W m)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ < 4) :
    Maps H W q δ (16*m) := by
  rcases le_or_gt (4*(m:ℝ)*q) 1 with ha|ha
  · have ht : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hu : q ≤ 1 := by nlinarith
    obtain ⟨f,g,h⟩ := total hm hd hd' hq hu hb
    refine ⟨f,g,fun I hw hi => ?_⟩
    obtain ⟨_,h₁,h₂,h₃,_,hl,hh⟩ := h I hi (empty_subset _) hw
    have h₄ := hereditary hq.le (hi.mono h₁) (rank H) hh
    refine ⟨h₁,h₂,h₃,?_,ordinary hd.le hq.le h₄⟩
    have hn : 0 ≤ allowance H m q δ (g (f I)) := by rw [allowance_eq];positivity
    rw [card_empty,Nat.cast_zero,zero_add] at hl
    exact (le_add_of_nonneg_right hn).trans (hl.trans (hf.allowed hm hq hd ha))
  · exact trivial_maps hq.le hd (by linarith) H W

end
end Flagship.Containers.Routing.Degree
