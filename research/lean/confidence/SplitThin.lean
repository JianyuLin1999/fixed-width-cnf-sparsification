import SplitThird
import SplitCurved

/-!
# Trace sizes after crossing into the preceding interval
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

theorem Family.slim (h : Family W w f T)
    (hu : left W w f T J ≤ m+t) (hp : RowAt f J P)
    (hx : 1+t < extra W w f J P) :
    ∃ s, 0 ≤ s ∧ s < 1 ∧ s = max 0 (2+t-extra W w f J P) ∧
      ∀ R, RowAt f P R → (R.card:ℝ) ≤ (2:ℝ)^m * curve s/8 := by
  let s := max 0 (2+t-extra W w f J P)
  have ha : 0 ≤ s := le_max_left _ _
  have hb : s < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨s,ha,hb,rfl,?_⟩
  intro R hr
  have hc : 2+t-extra W w f J P ≤ s := le_max_right _ _
  have hd := h.translate (h.curved_prior J s ha hb) hb (ssubset_trans hr.sub hp.sub)
    hr.ne (m:=m) (k:=3) (by
      push_cast
      linarith [h.price_drop hr,left_drop (T:=T) hp (le_refl (extra W w f J P))])
  norm_num at hd
  exact hd

theorem Family.other_side (h : Family W w f T)
    (hu : left W w f T J ≤ m+t) (hr : RowAt f J R₀)
    (hi : i ∈ R₀) (hiq : i ∉ Q) (hq : RowAt f J Q)
    (hx : 1+t < extra W w f J R₀) :
    ((Q ∩ R₀).card : ℝ) ≤ (2:ℝ)^m*(25/16)/8 := by
  by_cases hn : (Q ∩ R₀).Nonempty
  · obtain ⟨s,_,hb,_,hd⟩ := h.slim hu hr hx
    obtain ⟨v,hv⟩ := hq.witness
    have hs : RowAt f R₀ (Q ∩ R₀) := by
      refine ⟨⟨inter_subset_right,fun h => hiq (mem_inter.mp (h hi)).1⟩,hn,v,?_⟩
      rw [←hv,inter_comm]
      ext j
      constructor
      · intro hx
        obtain ⟨h₁,h₂⟩ := mem_omissions.mp hx
        exact mem_inter.mpr ⟨h₁,mem_omissions.mpr ⟨hr.sub.1 h₁,h₂⟩⟩
      intro hx
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
      exact mem_omissions.mpr ⟨h₁,(mem_omissions.mp h₂).2⟩
    exact (hd _ hs).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (curve_top hb.le) (by positivity)) (by norm_num))
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  positivity

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
