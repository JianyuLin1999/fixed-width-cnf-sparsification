import HeredityComparison
import ReachPrice
import SquareMaps

/-!
# A stretched exponential ceiling with no local size assumption
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


def threshold (l : ℕ) : ℝ := 524288*l^3
def height (l : ℕ) : ℕ := 2^(l^3)*2^l

theorem positive (hl : 16 ≤ l) : 0 < threshold l := by
  have hl₀ : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  unfold threshold;positivity

theorem one_interval (hl : 16 ≤ l) (hr : ranked H W (height l)) (hq : 0 < q)
    (hp : threshold l*q ≤ p) (hp' : p ≤ 1) (hw : Heavy q y H) (hy : p*y ≤ q*2^l) :
    p*y ≤ 4*q*D H W p ∅ := by
  obtain ⟨G,hg,hc⟩ := ceiling hl hq hp hp' hr
  have h₀ := positive hl
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  have h₁ : y ≤ min (2^l*(q/p)) (bill q G) := by
    rw [←mul_div_assoc,le_min_iff,le_div_iff₀ hp₀,mul_comm y]
    exact ⟨hy.trans_eq (mul_comm ..),hw G hg⟩
  have h₂ := h₁.trans hc
  rwa [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hp₀,mul_comm y] at h₂

theorem full (hl : 16 ≤ l) (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ height l)
    (hq : 0 < q) (hp : threshold l*q ≤ p) (hu : p ≤ 1)
    (hw : Heavy q y H) (hy : 2*threshold l*y ≤ 2^l) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  by_cases he : ∅ ∈ H
  · have hz : okay H = fun _ => 0 := by
      funext X
      exact if_neg (fun hh => hh ∅ he (empty_subset _))
    simpa [hz,coin] using (Real.exp_pos (-(p*y/(4*q)))).le
  have hh : ranked H W (height l) :=
    fun E ha => ⟨nonempty_iff_ne_empty.mpr (fun he' => he (he' ▸ ha)),hr E ha⟩
  have h₀ := positive hl
  have hp' : 0 ≤ p := le_trans (by positivity) hp
  refine (probability_bound hp' hu hh.base).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [←start_loss hh.base hp',div_le_iff₀ (by positivity)]
  obtain ⟨n,u,h₁,h₂,h₃,h₄⟩ := Reach.divide (by positivity) hp
  have hu₀ : 0 ≤ u := le_trans (by positivity) h₁
  have hh₀ : u*y ≤ q*2^l := by
    by_cases h : 0 ≤ y
    · linarith [mul_le_mul_of_nonneg_right h₂ h,mul_le_mul_of_nonneg_left hy hq.le]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hu₀ (le_of_not_ge h)) (by positivity)
  have he := one_interval hl hh hq h₁ (h₃.trans hu) hw hh₀
  have hd := amplify_loss hu₀ hh.base n
  rw [h₄] at hd
  calc
    _ = n*(u*y) := by rw [←mul_assoc,h₄]
    _ ≤ n*(4*q*D H W u ∅) := by gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hd hq.le]

theorem stretched (hl : 16 ≤ l) (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ height l)
    (hq : 0 < q) (hp : threshold l*q ≤ p) (hu : p ≤ 1) (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*min (2^l/(2*threshold l)) y/(4*q))) := by
  have h₀ := positive hl
  exact full hl hr hq hp hu (fun G hg => (min_le_right ..).trans (hw G hg))
    (by simpa [mul_div_cancel₀ _ (show 2*threshold l ≠ 0 by positivity)] using
      (mul_le_mul_of_nonneg_left (min_le_left (2^l/(2*threshold l)) y)
      (show 0 ≤ 2*threshold l by positivity)))

theorem minimum (hl : 16 ≤ l) (hr : ranked H W (height l)) (hq : 0 < q)
    (hp : threshold l*q ≤ p) (hu : p ≤ 1) :
    coin W p (okay H) ≤ Real.exp (-(p*min (2^l/(2*threshold l)) (Half.τ q H)/(4*q))) := by
  obtain ⟨_,_,_,hw⟩ := Half.optimal hr.base q
  exact stretched hl (fun E hE => (hr E hE).2) hq hp hu hw

theorem density (hl : 16 ≤ l) (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ height l)
    (hq : 0 < q) (hp : threshold l*q ≤ p) (hu : p ≤ 1)
    (hw : Heavy q (4*δ*q*W.card) H) (hy : 8*threshold l*δ*q*W.card ≤ 2^l) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  refine (full hl hr hq hp hu hw (by linarith)).trans_eq ?_
  congr 2
  field_simp

end
end Flagship.Containers.Routing.Sprinkle.Heredity
