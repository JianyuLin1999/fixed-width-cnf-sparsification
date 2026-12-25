import JumpBudget

/-!
# The saving from the next leaf in the order
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
def leftGain (w : V → ℝ) (B : Finset V) (C : I → Finset V) (L R : Finset I)
    (m : ℕ) (v U A : ℝ) :=
  gain m v U A (mass w (remain B C L)) R.card (∑ i ∈ L \ R, cut w B C i)

def bonus (w : V → ℝ) (B : Finset V) (C : I → Finset V) (L R : Finset I)
    (v : ℝ) (i : I) :=
  (1-v)*(((L \ R).card:ℝ)*cut w B C i - ∑ j ∈ L \ R, cut w B C j)/2

variable {C : I → Finset V} {v U A : ℝ}

theorem LocalData.advance (h : LocalData w B C L m T v U A ε)
    (hR : R ⊆ L) (hi : i₀ ∈ L \ R)
    (hr : funds w B C L (insert i₀ R) m (leftGain w B C L (insert i₀ R) m v U A)) :
    funds w B C L R m (leftGain w B C L R m v U A + bonus w B C L R v i₀) := by
  have hi' := mem_sdiff.mp hi
  have hc : R.card ≤ m := by
    have := card_le_card (insert_subset hi'.1 hR)
    rw [card_insert_of_notMem hi'.2,h.count] at this
    omega
  have hcount : ((L \ R).card:ℝ) = (m:ℝ)+1-R.card := by
    rw [card_sdiff_of_subset hR,h.count,Nat.cast_sub (by omega),Nat.cast_succ]
  have he : L \ insert i₀ R = (L \ R).erase i₀ := by ext; simp; grind
  have hs : (∑ i ∈ L \ insert i₀ R, cut w B C i) =
      (∑ i ∈ L \ R, cut w B C i)-cut w B C i₀ := by
    rw [he,eq_sub_iff_add_eq]
    exact sum_erase_add _ _ hi
  obtain ⟨h₁,h₂,h₃,_⟩ := rate_bounds h.pos h.light hR (b:=A) (fun i hi => h.cap i (hR hi))
  have h₄ := step_lower (Nat.cast_nonneg (α:=ℝ) m) h.low h.high
    (Nat.cast_nonneg (α:=ℝ) R.card) (by exact_mod_cast hc) h.nonneg
    (show 0 ≤ cut w B C i₀ from saving_nonneg _ _) (h.cap i₀ hi'.1) h₁ h₂ h₃ (h.next hR hi)
  refine (extend h.pos h.light (by positivity) hR hi'.2 hr).weaken ?_
  unfold leftGain bonus
  rw [hs,card_insert_of_notMem hi'.2,Nat.cast_succ,hcount,←gain_step]
  exact add_le_add h₄ le_rfl

theorem bonus_nonneg (hv : v ≤ 1) (hi : ∀ j ∈ L \ R, cut w B C j ≤ cut w B C i₀) :
    0 ≤ bonus w B C L R v i₀ := by
  have h := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul] at h
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h)) (by norm_num)

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
