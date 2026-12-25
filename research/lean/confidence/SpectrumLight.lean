import SpectrumBill
import SpectrumUnitPack
import SpectrumMultiply

/-!
# A sharp score bound for all costs below one
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem Margin.light [Fintype I] {f g : I → Finset V} {J : I → Graph V}
    {e : I → ℝ} (hd : Margin r δ) (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hc : Costly H w T) (hl : 1-δ ≤ T) (hu : T ≤ 1) (ht : 6 ≤ t)
    (hm : Fintype.card I ≤ r) (hf : ∀ i, Reserve H W w T 4 (g i) (f i) (J i) (e i))
    (hn : ∀ i, T-δ ≤ mass w (g i)) (he : ∀ i, T + e i ≤ 1)
    (hs : ∀ i j, i ≠ j → 1/2-2*δ ≤ mass w (g i \ g j)) :
    (∑ i, exp (-(t*(T+e i)))) + exp (-t) ≤
      exp (-(t*T)) + Fintype.card I * exp (-t) := by
  classical
  have hT : 7/8 ≤ T := by linarith [hd.small]
  have h₁ (i) : e i ≤ δ := by linarith [he i]
  have h₂ (i) : 0 ≤ e i := (hf i).nonneg hw hc (by norm_num)
  have h₃ (i) : Fragments.price w (J i) ≤ δ := by
    linarith only [(hf i).paid hw hc,h₁ i,hd.pos]
  have near (i) : Near H W w T δ (f i) := by
    refine ⟨(hf i).base,le_trans (hn i) (mass_mono hw (hf i).sub),
      ((hf i).limit hw (by norm_num)).trans (by linarith [h₁ i]),_,(hf i).hits,?_⟩
    linarith [hd.pos,h₃ i]
  have h₄ := reserve_gap hw (by norm_num : (1:ℝ) ≤ 4) hf hn h₁ hs (by linarith [hd.small])
  have h₅ := hd.shared hw (Nat.le_succ_of_le hm) W (f:=f) fun i j hij =>
    collision hw hc hd.small hl (by linarith [hd.pos]) (near i) (near j) (h₄ i j hij)
  have h₆ : (∑ i, Fragments.price w (J i)) ≤ 1/8 := by
    have h := sum_le_sum (s:=univ) fun i _ => h₃ i
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    linarith only [h,hd.linear (Nat.le_succ_of_le hm)]
  have hp : T ≤ ∏ i, (T+e i) := by
    rcases isEmpty_or_nonempty I with h|h
    · simpa using hu
    exact product_bill hw hr hc hT (fun i => (hf i).base)
      (fun i => (hf i).hits) (fun i => (hf i).total) he h₆ h₅
  have h₇ := merge_product (u:=fun i => T+e i) ht (fun i => by linarith [h₂ i]) he
    univ (le_trans (by linarith : (1:ℝ)/2 ≤ T) hp)
  rw [card_univ] at h₇
  exact h₇.trans (add_le_add
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp (by linarith)))) le_rfl)

end
end Flagship.Containers.Routing.Precision.Spectrum
