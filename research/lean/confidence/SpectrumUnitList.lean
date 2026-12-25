import SpectrumLight

/-!
# The unit-price score for a full list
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

theorem Margin.list {C : Finset V → Finset V} {F : Finset V → Graph V}
    {e : Finset V → ℝ} (hd : Margin r δ)
    (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hc : Costly H w T)
    (hl : 1-δ ≤ T) (hu : T ≤ 1) (ht : 6 ≤ t)
    (ha : A.card ≤ r) (hs : Separated H W w T δ A)
    (hf : ∀ B ∈ A, Reserve H W w T 4 B (C B) (F B) (e B)) :
    (∑ B ∈ A, exp (-(t*(T+e B)))) + exp (-t) ≤ exp (-(t*T)) + r * exp (-t) := by
  let L := A.filter fun B => T+e B ≤ 1
  have hsub : L ⊆ A := filter_subset _ _
  have hm : Fintype.card ↥L ≤ r := by
    rw [Fintype.card_coe]; exact (card_le_card hsub).trans ha
  have h₁ := hd.light (g:=fun i : L => i.val) (f:=fun i => C i.val) (J:=fun i => F i.val)
    (e:=fun i => e i.val) hw hr hc hl hu ht hm (fun i => hf _ (hsub i.property))
    (fun i => (hs.1 _ (hsub i.property)).choose_spec.1.2.1)
    (fun i => (mem_filter.mp i.property).2)
    (fun i j hij => hs.2 _ (hsub i.property) _ (hsub j.property)
      (fun h => hij (Subtype.ext h)))
  rw [Fintype.card_coe] at h₁
  let a (B : Finset V) := exp (-(t*(T+e B)))
  have h₂ : (∑ B ∈ L, a B) + exp (-t) ≤ exp (-(t*T)) + L.card * exp (-t) := by
    rw [←sum_attach L a]
    exact h₁
  have h₃ : (∑ B ∈ A \ L, a B) ≤ (A \ L).card * exp (-t) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro B hB
    obtain ⟨hB,hn⟩ := mem_sdiff.mp hB
    have hx := le_of_not_ge (show ¬ T+e B ≤ 1 from fun h => hn (mem_filter.mpr ⟨hB,h⟩))
    exact exp_le_exp.mpr (by nlinarith)
  have h₄ : ((A \ L).card:ℝ) + L.card ≤ r := by
    exact_mod_cast (show (A \ L).card + L.card ≤ r by rwa [card_sdiff_add_card_eq_card hsub])
  rw [←sum_sdiff hsub]
  change (∑ B ∈ A \ L, a B) + (∑ B ∈ L, a B) + _ ≤ _
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ (exp_pos (-t)).le]

end
end Flagship.Containers.Routing.Precision.Spectrum
