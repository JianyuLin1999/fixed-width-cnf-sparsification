import SplitTrace

/-!
# Two alternative neighbors of the same row
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

theorem Family.three_rows (h : Family W w f T)
    (hu : left W w f T J ≤ m+t) (ht : t < 1) (ih : Prior W w f T J t 1)
    (hp : RowAt f J P) (ha : RowAt f J A₀) (hb : RowAt f J B₀)
    (hi : i ∈ P) (hi' : i ∉ A₀) (hj : j ∈ A₀) (hj' : j ∉ B₀)
    (hk : k₀ ∈ B₀) (hk' : k₀ ∉ P) :
    (((P ∩ A₀) ∩ B₀).card:ℝ) ≤ (2:ℝ)^m/8 := by
  let S := P ∩ A₀ ∩ B₀
  have hs : S ⊆ P := inter_subset_left.trans inter_subset_left
  by_cases hn : S.Nonempty
  · have hd := h.cyclic_gain hp ha hb hi hi' hj hj' hk hk' hs
      (inter_subset_left.trans inter_subset_right) inter_subset_right
    have hl : left W w f T S ≤ m+t-(↑(3:ℕ):ℝ) := by
      have hh := extra_add (w:=w) (W:=W) (f:=f) (hs.trans hp.sub.1)
      unfold left at *
      push_cast
      linarith
    have hh : S ⊂ J := ⟨hs.trans hp.sub.1,fun he => hp.sub.2 (he.trans hs)⟩
    have h₁ := h.translate ih ht hh hn hl
    norm_num at h₁
    exact h₁
  change (S.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  positivity

theorem Match.witness (p : Match f J P Q) (hr : RowAt f J R₀)
    (hd : Disjoint P R₀) (hj : j ∈ R₀) (hj' : j ∉ Q) :
    ∃ k ∈ Q, k ∉ R₀ := by
  apply not_subset.mp
  intro he
  exact hj' ((eq_of_subset_of_card_le he (p.largest _ hr hd)).symm ▸ hj)

theorem Family.alternatives (h : Family W w f T) (p : Match f J P Q)
    (hu : left W w f T J ≤ m+t) (ht : t < 1) (ih : Prior W w f T J t 1)
    (hr : RowAt f J R₀) (hd : Disjoint P R₀) (hj : j ∈ R₀) (hj' : j ∉ Q)
    (hy : extra W w f J Q ≤ 1+t) (hz : extra W w f J R₀ ≤ 1+t) :
    (1-t)*((1-t)*P.card) ≤ (2:ℝ)^m/8 := by
  obtain ⟨k,hk,hk'⟩ := p.witness hr hd hj hj'
  have h₀ : 0 ≤ 1-t := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 1-t ≤ 2-extra W w f J Q)
    (mul_nonneg h₀ (Nat.cast_nonneg P.card)) |>.trans_eq (mul_left_comm _ _ _))
  have h₁ : (2-extra W w f J Q)*P.card ≤ (2:ℝ)^m/8/(1-t) := by
    apply h.trace_bound p.second p.first.sub.1 p.apart.symm (hr.sub.1 hj) hj'
    intro A ha hda hja
    obtain ⟨i,hi,hi'⟩ := p.symm.witness ha hda hja
      (fun h => disjoint_left.mp hd h hj)
    rw [le_div_iff₀ (by linarith : 0 < 1-t),mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 1-t ≤ 2-extra W w f J R₀)
      (Nat.cast_nonneg _)) ?_
    apply h.trace_bound hr (inter_subset_left.trans p.first.sub.1)
      (hd.symm.mono_right inter_subset_left) (p.second.sub.1 hk) hk'
    intro B hb hdb hkb
    exact h.three_rows hu ht ih p.first ha hb hi hi' hja
      (fun h => disjoint_left.mp hdb hj h) hkb (fun h => disjoint_left.mp p.apart h hk)
  rw [le_div_iff₀ (by linarith : 0 < 1-t),mul_comm] at h₁
  exact h₁

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
