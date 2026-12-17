import SquareClock

/-!
# Paying for an adaptive split of the family
-/
namespace Flagship.Containers.Routing.Square
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ b u c z : ℝ} {m k n r i h : ℕ}


theorem carry (hh : (0:ℝ) < h) (hq : 0 < q) (hx : x ≤ 2*(h:ℝ)^2-((i:ℝ)+1)*h)
    (hu : (3*h+i:ℝ)*q*y ≤ (3*h+((i:ℝ)+1))*q*x) :
    y ≤ 2*(h:ℝ)^2 - (i:ℝ)*h := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3*h+i:ℝ)*q)
  refine hu.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
  have h₀ : 0 ≤ (h+2*i+1:ℝ)*q*h := by positivity
  linarith

theorem halve (hh : 12 ≤ h) (hq : 0 < q) (ha : 32*q ≤ a)
    (hp : p = 16*h*a) (hb : 0 ≤ b)
    (hr : ranked H W (2*(2^i*h))) (em : m = trials h i)
    (hd : D H W (m*a+b) ∅ ≤ 2*(h:ℝ)^2-((i:ℝ)+1)*h) :
    ∃ X ⊆ W, Legal H X ∧ ranked (small H (2*(2^i*h)) X) W (2^i*h) ∧
      D (small H (2*(2^i*h)) X) W b ∅ ≤ 2*(h:ℝ)^2-i*h ∧
      (3*h+i:ℝ)*q*D (small H (2*(2^i*h)) X) W b ∅ +
        (h:ℝ)*p*bill q (big H (2*(2^i*h)) X) ≤ (3*h+((i:ℝ)+1))*q*D H W (m*a+b) ∅ := by
  subst m
  have hh' : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have ha' : 0 < a := by linarith
  have hp' : 0 < p := hp.symm ▸ (by positivity : 0 < 16*h*a)
  have hm : 0 < trials h i := by unfold trials;exact Nat.succ_pos _
  have hk : h ≤ 2^i*h := Nat.le_mul_of_pos_left h (by positivity)
  have he := hd.trans ((sub_le_self _ (by positivity)).trans (enough h i))
  have hc : 0 ≤ (3*h+i:ℝ)*q := by positivity
  obtain ⟨X,hX,hx,hl⟩ := select hr hq ha hb hm he hc
  have he' : (h:ℝ)*p ≤ a*2^(2^i*h) := by
    rw [hp]
    exact le_trans (by ring_nf; exact le_rfl)
      (mul_le_mul_of_nonneg_left (premium hh hk) ha'.le)
  rw [show (3*h+i:ℝ)*q+q=(3*h+((i:ℝ)+1))*q by ring] at hl
  have hu := (add_le_add (mul_le_mul_of_nonneg_left (next_loss hb hx (2^i*h) W) hc)
    (mul_le_mul_of_nonneg_right he' (bill_pos hq.le (big H (2*(2^i*h)) X)))).trans hl
  refine ⟨X,hX,hx,next_rank hr X,carry hh' hq hd ?_,hu⟩
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (bill_pos hq.le _))) hu

end
end Flagship.Containers.Routing.Square
