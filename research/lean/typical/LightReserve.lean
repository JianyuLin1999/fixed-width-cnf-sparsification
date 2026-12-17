import PaidDescent

/-!
# Only a quadratic surcharge for keeping all admissible insertion costs small
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


def surcharge (h : ℕ) (x : ℝ) :=
  factor (2*h) * growth (2*h) x ^ (2*h) * initial h x

def fraction (h : ℕ) (a : ℝ) := a / (((2*h:ℕ)+1:ℝ)*2*2^(2*h))
def extraCost (h j : ℕ) (x M : ℝ) := surcharge h x * M * (M+1)/j

theorem surcharge_nn (h : ℕ) (hx : 0 < x) : 0 ≤ surcharge h x := by
  have := factor_pos (2*h)
  have := growth_pos (2*h) hx
  unfold surcharge initial
  positivity

theorem extra_nn (h j : ℕ) (hx : 0 < x) (hm : 0 ≤ M) : 0 ≤ extraCost h j x M := by
  have := surcharge_nn h hx
  unfold extraCost
  positivity

theorem fraction_pos (h : ℕ) (ha : 0 < a) : 0 < fraction h a := by
  unfold fraction
  positivity

theorem reserve_estimate (hf : mass q F ≤ M) (hx : 0 < x) (hq : 0 < q)
    (hd : mass q D ≤ initial h x * mass q F * (mass q F+1)/j) :
    factor (2*h) * (growth (2*h) x ^ (2*h)*mass q D) ≤ extraCost h j x M := by
  have hg := growth_pos (2*h) hx
  have h₁ := factor_pos (2*h)
  have h₂ : 0 ≤ initial h x := by unfold initial; positivity
  have h₃ := mass_nn hq.le F
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ growth (2*h) x ^ (2*h))) h₁.le).trans
  rw [extraCost,surcharge,←mul_div_assoc,←mul_div_assoc]
  have he : factor (2*h)*(growth (2*h) x^(2*h)*
      (initial h x * mass q F * (mass q F+1))) =
      factor (2*h)*growth (2*h) x^(2*h)*initial h x*mass q F*(mass q F+1) := by ring
  rw [he]
  have hm := h₃.trans hf
  gcongr

theorem protected_low (hn : 0 < n) (hx : x = fraction h a)
    (h₁ : protectedBy F F (2*(x*n)+(2*h:ℕ)*(2*(x*n))) X) :
    Light H F (2*h) a X := by
  intro C hc hf
  apply (cost_tokens _ _ _ _).trans
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
  apply (mul_le_mul_of_nonneg_right (h₁ C hc hf) (by positivity : 0 ≤ (2:ℝ)^(2*h))).trans_eq
  rw [hx,fraction]
  have hh : ((2*h:ℕ)+1:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem enlarge (hn : 0 < n) (ha : Uniform A j) (hj : 1 ≤ j)
    (hf : Ranked h F) (hc : Capped q F) (he : q = (j:ℝ)/n) (hq' : q ≤ 1)
    (hp : 0 < a) (hx : x = fraction h a)
    (hF : mass q F ≤ M) (hm : M ≤ x*j) (hz : extraCost h j x M ≤ x*j) :
    ∃ G, F ⊆ G ∧ Ranked (2*h) G ∧ toll q G ≤ toll q F + extraCost h j x M ∧
       avg A (fun X => flag (¬Light H G (2*h) a X)) ≤ ((2*h:ℕ)+1:ℝ)*(2*Real.exp (-2*j)) := by
  have hx' : 0 < x := hx.symm ▸ fraction_pos h hp
  have hq : 0 < q := he.symm ▸ (by positivity : 0 < (j:ℝ)/n)
  have hb : 0 < x*n := by positivity
  have hh : q*(x*n) = x*j := by rw [he];field_simp
  obtain ⟨D,hr,hd,hD⟩ := project_twice ha hj hf hc hq hq' hx' hb hh (hF.trans hm)
  have hr' := reserve_estimate hF hx' hq hd
  have hg := growth_pos (2*h) hx'
  have h₀ := mass_nn hq.le D
  have h₁ := (le_mul_of_one_le_left (by positivity : 0 ≤ growth (2*h) x ^ (2*h)*mass q D)
    (factor_one _)).trans (hr'.trans hz)
  obtain ⟨G,hs,hg',hw,hG⟩ := paid_descent ha hj hr le_rfl hq hx' hb hh h₁
  refine ⟨F ∪ G,subset_union_left,(hf.mono (by omega)).union hg',?_,?_⟩
  · exact (toll_union hq.le _ _).trans (add_le_add_right ((toll_le hq.le hg').trans
      ((mul_le_mul_of_nonneg_left hw (factor_pos _).le).trans hr')) _)
  have h₂ := fail_pair (fun _ h₁ h₂ => protected_low (H:=H) hn hx
    (protected_union hs h₁ h₂)) hD hG
  rw [add_mul,one_mul,add_comm _ (2*Real.exp _)]
  exact h₂

end
end Typical.Survival
