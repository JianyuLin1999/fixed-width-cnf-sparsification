import BarrierTensor

/-!
# A uniform upper bound for the pointwise loss
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem every_base (hp : 0 ≤ p) (hx : Legal H X) (W : Finset V) (t : ℝ) :
    base W p t ≤ score H W t p X := by
  let K := powersetCard 1 W
  have hl : Legal K ∅ := by
    intro E he h
    have he' := (mem_powersetCard.mp he).2
    have hm := card_le_card h;simp [he'] at hm
  have ha : ∀ Y ⊆ W, Legal K Y → Y = ∅ := by
    intro Y hy hh
    apply eq_empty_of_forall_notMem
    intro v hv
    exact hh {v} (mem_powersetCard.mpr ⟨singleton_subset_iff.mpr (hy hv),card_singleton v⟩)
      (singleton_subset_iff.mpr hv)
  have hb : Allows H W X K := fun Y hy hh => by simpa [ha _ hy hh] using hx
  apply le_trans _ (lower hb _ _)
  rw [ratio,le_div_iff₀ (Z_pos (by positivity) hl W)]
  exact (just_empty t (p/4) (fun Y hy hh => ha Y hy (by simpa using hh))).ge

theorem three_quarters (hp : 0 ≤ p) (ht : t ≤ p) (H : Graph V) (W X : Finset V) :
    debt H W t p X ≤ 3/4*(W.card:ℝ)*p := by
  by_cases hl : Legal H X
  · have h := Real.log_le_log (base_pos W p t) (every_base hp hl W t)
    rw [base,Real.log_exp] at h
    unfold score at h
    unfold debt lossAt
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) W.card)]
  · unfold debt lossAt
    rw [val_zero hl,Real.log_zero,neg_zero];positivity

theorem plain (hp : 0 < p) (ht : t ≤ p) (hq : 0 < q) (hm : 2*q*W.card ≤ M)
    (H : Graph V) (X : Finset V) (s : ℕ) :
    charge H W X t p M q s = bill q (remain H (low H W X t p s) X) := by
  refine if_pos ((three_quarters hp.le ht H W X).trans ?_)
  rw [←mul_div_assoc,le_div_iff₀ hq]
  nlinarith [mul_le_mul_of_nonneg_right hm hp.le,
    show 0 ≤ W.card*p*q by positivity]

end
end Flagship.Containers.Routing.RatioBound.Barrier
