import SquareInduct
import HalfCost
import CoinLaw

/-!
# Two unconditional avoidance bounds with a logarithmic rank threshold
-/
namespace Flagship.Containers.Routing.Square
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ b u c z : ℝ} {m k n r i h : ℕ}


theorem tail (hh : 12 ≤ h) (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ 2^h*h)
    (hq : 0 < q) (hp : 512*h*q ≤ p) (hu : p ≤ 1) (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-min ((h:ℝ)^2) (p*y/(4*q))) := by
  by_cases he : ∅ ∈ H
  · have hz : okay H = fun _ => 0 := by
      funext X
      exact if_neg (fun hh => hh ∅ he (empty_subset _))
    simpa [hz,coin] using (Real.exp_pos (-min ((h:ℝ)^2) (p*y/(4*q)))).le
  have hh' : ranked H W (2^h*h) :=
    fun E ha => ⟨nonempty_iff_ne_empty.mpr (fun he' => he (he' ▸ ha)),hr E ha⟩
  have h₀ : 0 ≤ p := le_trans (by positivity) hp
  refine (probability_bound h₀ hu hh'.base).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [←start_loss hh'.base h₀]
  rcases le_total ((h:ℝ)^2) (D H W p ∅) with hc|hc
  · exact min_le_of_left_le hc
  obtain ⟨G,hg,hl⟩ := comparison hh hq hp hh' hc
  exact min_le_of_right_le ((div_le_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left (hw G hg) h₀).trans (hl.trans_eq (mul_comm _ _))))

theorem moderate (hh : 12 ≤ h) (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ 2^h*h)
    (hq : 0 < q) (hp : 512*h*q ≤ p) (hu : p ≤ 1)
    (hw : Heavy q y H) (hy : p*y ≤ 4*q*(h:ℝ)^2) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  have he : p*y/(4*q) ≤ (h:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity),mul_comm _ (4*q)];exact hy
  simpa only [min_eq_right he] using tail hh hr hq hp hu hw

theorem density (hh : 12 ≤ h) (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ 2^h*h)
    (hq : 0 < q) (hp : 512*h*q ≤ p) (hu : p ≤ 1)
    (hw : Heavy q (4*δ*q*W.card) H) (hy : δ*p*W.card ≤ (h:ℝ)^2) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  have h₁ := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 4*q)
  refine (moderate hh hr hq hp hu hw (by linarith)).trans_eq ?_
  congr 2
  field_simp

theorem minimum (hh : 12 ≤ h) (hr : ranked H W (2^h*h))
    (hq : 0 < q) (hp : 512*h*q ≤ p) (hu : p ≤ 1) :
    coin W p (okay H) ≤ Real.exp (-min ((h:ℝ)^2) (p*Half.τ q H/(4*q))) := by
  obtain ⟨_,_,_,hw⟩ := Half.optimal hr.base q
  exact tail hh (fun E hE => (hr E hE).2) hq hp hu hw

end
end Flagship.Containers.Routing.Square
