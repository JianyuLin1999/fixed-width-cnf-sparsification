import PivotalDifferential

/-!
# Price tradeoff for an arbitrary bounded-rank family
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

theorem trade (hr : ranked H W r) (hr' : 0 < r) (hq : 0 < q)
    (hx : 0 < x) (hc : 0 < c) (hp : (r+c*(Real.exp x-1))*q ≤ x*p) :
    Pays H W q p c := by
  have hf : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  let b := r*q/x
  have hb : 0 < b := by unfold b; positivity
  have ht : b < p := by
    rw [show b = r*q/x from rfl,div_lt_iff₀ hx]
    linarith [mul_pos (mul_pos hc he) hq]
  obtain ⟨G,hg,hu⟩ := interval hr hr' hq.le hb ht
  have heq : r*q/b = x := by unfold b; field_simp
  rw [heq] at hu
  have hd : b*(Real.exp x-1)*c ≤ (p-b)*r := by
    unfold b
    field_simp
    nlinarith
  have hw : 0 ≤ bill q G := by
    rw [bill_sum]
    exact sum_nonneg fun _ _ => by positivity
  refine ⟨G,hg,le_of_mul_le_mul_left ?_ (mul_pos hb he)⟩
  rw [←mul_assoc]
  exact ((mul_le_mul_of_nonneg_right hd hw).trans hu).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (loss_positive_base hf hb.le)) (mul_pos hb he).le)

theorem prob (hb : Based H W) (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Pays H W q p c) :
    ∃ G, Covers G H ∧ coin W p (okay H) ≤ Real.exp (-(c * bill q G)) := by
  obtain ⟨G,hg,hb'⟩ := h
  have hm : Antitone (okay H) := by
    intro X Y hs
    by_cases h : Legal H Y
    · simp [okay,h,h.mono hs]
    · simp only [okay,if_neg h]; split <;> norm_num
  refine ⟨G,hg,(compare_coin hp hp' W hm).trans ?_⟩
  obtain ⟨hz,he⟩ := log_okay (fun E hh => (hb E hh).1) hp W
  rwa [← Real.log_le_iff_le_exp hz,he,neg_le_neg_iff]

end Pivotal

end
end Flagship.Containers.Routing
