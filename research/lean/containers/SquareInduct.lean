import SquareDrop

/-!
# Rank-only induction with a square budget for the logarithmic loss
-/
namespace Flagship.Containers.Routing.Square
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ b u c z : ℝ} {m k n r i h : ℕ}


theorem induction (hh : 12 ≤ h) (hq : 0 < q) (ha : 32*q ≤ a) (hp : p = 16*h*a)
    (ht : p/2 + (total h i:ℝ)*a ≤ t) (hr : ranked H W (2^i*h))
    (hd : D H W t ∅ ≤ 2*(h:ℝ)^2 - (i:ℝ)*h) :
    ∃ G, Covers G H ∧ (h:ℝ)*p*bill q G ≤ (3*h+i:ℝ)*q*D H W t ∅ := by
  have hh' : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have ha' : 0 < a := by linarith
  have hp' : 0 < p := by rw [hp];positivity
  induction i generalizing H t with
  | zero =>
    rw [pow_zero,one_mul] at hr
    have ht' : 512*(h:ℝ)*q ≤ p := by
      rw [hp]
      linarith [mul_le_mul_of_nonneg_left ha hh'.le]
    have ht₀ : p/2 ≤ t :=
      le_trans (le_add_of_nonneg_right (by positivity)) ht
    obtain ⟨G,hg,hu⟩ := reserve hq hh ht' ht₀ hr
    exact ⟨G,hg,by rw [Nat.cast_zero];linarith [mul_le_mul_of_nonneg_left hu hh'.le]⟩
  | succ i ih =>
    let m := trials h i
    let b := t-(m:ℝ)*a
    have he : t = (m:ℝ)*a+b := by unfold b;ring
    rw [show total h (i+1) = total h i + m by unfold total;rw [sum_range_succ],
      Nat.cast_add,add_mul] at ht
    have hb : p/2 + (total h i:ℝ)*a ≤ b := by linarith
    have hb' : 0 ≤ b := le_trans (by positivity) hb
    rw [pow_succ',mul_assoc] at hr
    rw [he,Nat.cast_succ] at hd
    obtain ⟨X,_,hx,hr',hd',hu⟩ := halve hh hq ha hp hb' hr (show m=trials h i from rfl) hd
    obtain ⟨G,hg,hc⟩ := ih hb hr' hd'
    let B := big H (2*(2^i*h)) X
    have hh₀ : bill q (B ∪ G) ≤ bill q B + bill q G := subadd (fun _ => hq.le) _ _
    refine ⟨B ∪ G,reach hx hg,?_⟩
    rw [he,Nat.cast_succ]
    apply le_trans (mul_le_mul_of_nonneg_left hh₀ (by positivity : 0 ≤ (h:ℝ)*p))
    rw [mul_add,add_comm]
    exact (add_le_add_left hc _).trans hu

theorem comparison (hh : 12 ≤ h) (hq : 0 < q) (hp : 512*h*q ≤ p)
    (hr : ranked H W (2^h*h)) (hd : D H W p ∅ ≤ (h:ℝ)^2) :
    ∃ G, Covers G H ∧ p*bill q G ≤ 4*q*D H W p ∅ := by
  let a := p/(16*h)
  have hh' : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have ha : 32*q ≤ a := by
    rw [show a = _ from rfl,le_div_iff₀ (by positivity)]
    linarith
  have hp' : p=16*h*a := by unfold a;field_simp
  have ht : p/2 + (total h h:ℝ)*a ≤ p := by
    have hs := mul_le_mul_of_nonneg_right (total_le h) (show 0 ≤ a by linarith)
    linarith [mul_nonneg hh'.le (show 0 ≤ a by linarith)]
  have he : D H W p ∅ ≤ 2*(h:ℝ)^2 - h*h := by linarith
  obtain ⟨G,hg,hc⟩ := induction hh hq ha hp' ht hr he
  exact ⟨G,hg,le_of_mul_le_mul_left (by linarith) hh'⟩

end
end Flagship.Containers.Routing.Square
