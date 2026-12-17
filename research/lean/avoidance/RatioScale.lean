import RatioTail

/-!
# Uncapped avoidance at the product of two logarithms
-/
namespace Flagship.Containers.Routing.RatioBound
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

omit [DecidableEq V] in
theorem elemental (hb : Based H W) (hq : 0 ≤ q) (hw : Heavy q y H) :
    y ≤ q*W.card := by
  let D := W.filter fun v => ∃ E ∈ H, v ∈ E
  let A := D.image (fun v => ({v} : Finset V))
  have hc : Covers A H := by
    constructor
    · intro E he
      obtain ⟨v,hv⟩ := (hb _ he).1
      have hh : v ∈ D := mem_filter.mpr ⟨(hb _ he).2 hv,E,he,hv⟩
      exact ⟨{v},mem_image_of_mem _ hh,singleton_subset_iff.mpr hv⟩
    · intro F hf
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      obtain ⟨E,he,hh⟩ := (mem_filter.mp hv).2
      exact ⟨singleton_nonempty _,E,he,singleton_subset_iff.mpr hh⟩
  refine (hw _ hc).trans ?_
  rw [bill_sum]
  calc
    _ = ∑ _ ∈ A, q := by
      apply sum_congr rfl
      intro F hf
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      rw [card_singleton,pow_one]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (card_image_le.trans (card_le_card (filter_subset _ _)))) hq

theorem steps_linear (hj : 1 ≤ j) (h : ℕ) : steps j h ≤ j*h := by
  induction h with
  | zero => simp [steps]
  | succ h ih => rw [steps,Nat.mul_succ];omega

theorem scale (hj : 1 ≤ j) (hh : 1 ≤ h) (hq : 0 < q)
    (hp : 4096*(j:ℝ)*h*q ≤ p) :
    multiplier j h*q ≤ p ∧ 3*q ≤ p := by
  have hx : (steps j h:ℝ) ≤ (j:ℝ)*h := by exact_mod_cast steps_linear hj h
  have hy : (1:ℝ) ≤ steps j h := by exact_mod_cast hh.trans (steps_ge j h)
  unfold multiplier
  constructor <;> linarith [mul_le_mul_of_nonneg_right hx hq.le,
    mul_le_mul_of_nonneg_right hy hq.le]

theorem logarithms (hj : 1 ≤ j) (hh : 1 ≤ h) (hn : W.card ≤ 2^j)
    (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ 2^h)
    (hq : 0 < q) (hp : 4096*(j:ℝ)*h*q ≤ p) (hu : p ≤ 1) (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(3*q))) := by
  by_cases he : ∅ ∈ H
  · have hz : okay H = fun _ => 0 := by
      funext X
      exact if_neg (fun hh => hh ∅ he (empty_subset _))
    simpa [hz,coin] using (Real.exp_pos (-(p*y/(3*q)))).le
  have hk : ranked H W (2^h) := fun E hm =>
    ⟨nonempty_iff_ne_empty.mpr (fun he' => he (he' ▸ hm)),hr E hm⟩
  obtain ⟨hp',hs⟩ := scale hj hh hq hp
  apply full hh hk hq hp' hu hw
  have hy := elemental hk.base hq.le hw
  have hn' : (W.card:ℝ) ≤ 2^j := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right (hs.trans hu) (Nat.cast_nonneg (α:=ℝ) W.card)]

end
end Flagship.Containers.Routing.RatioBound
