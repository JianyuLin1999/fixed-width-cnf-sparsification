import Inflation

/-!
# The finite adversarial lower bound at the correct first-order price
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


theorem inflation (hj : 1 ≤ j) (ha : 0 < a) (hp : 0 ≤ M)
    (hm : M+1 ≤ tolerance h a * j) (hz : 0 ≤ z)
    (he : z ≤ M + extraCost h j (fraction h a) M) :
    relative (2*h) j z ≤ 1/2 ∧
    slacken (2*h) j z ^ (2*h+1) * z ≤ M + loss h a * M * (M+1)/j := by
  obtain ⟨_,hb,hc⟩ := small_budget hj ha hp hm
  have hg : z ≤ 2*M := by linarith
  obtain ⟨hu,hv⟩ := adjust_power hj hz hg hc
  have ht := adjust_nn (2*h)
  refine ⟨hu,(mul_le_mul_of_nonneg_right hv hz).trans ?_⟩
  rw [add_mul,one_mul]
  refine (add_le_add he (mul_le_mul_of_nonneg_left hg (by positivity :
    0 ≤ adjust (2*h) * ((M+1)/j)))).trans_eq ?_
  unfold extraCost loss
  ring

def residual (r j t : ℕ) (d : ℝ) := j * leakage r j (9 * bill j t ^ 4 * d)

theorem priced (hn : 0 < n) (ha : Uniform A j) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hh : 0 < h) (hf : Ranked h F) (hp : 0 < a) (hp' : a ≤ 1/2) (hd : 0 ≤ d)
    (hm : Mixed H A (2*h) t d) (ht : t ≤ j) (hu : 2*h*u+2*h ≤ t)
    (hv : a ^ u ≤ d) (he : ((2*h:ℕ)+1:ℝ)*(2*Real.exp (-2*j)) ≤ d)
    (hM : tick F j ≤ M) (hb : M+1 ≤ tolerance h a * j) :
    (Real.exp (-(M + loss h a * M * (M+1)/j)) - residual (2*h) j t d) * A.card ≤
      ((avoids A F).card:ℝ) := by
  have hq : 0 < (j:ℝ)/n := by positivity
  have hq' : (j:ℝ)/n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hjn) (by positivity)
  have hnM := (toll_nn hq.le F).trans hM
  obtain ⟨hx,hy,_⟩ := small_budget hj hp hnM hb
  obtain ⟨G,hr,hs,hcost,hc⟩ := promote hq.le hf
  obtain ⟨B,hB,hr',hcost',hL⟩ := enlarge (H:=H) hn ha hj hr hc rfl hq' hp rfl
    ((mass_le hq.le G).trans (hcost.trans hM)) hx (hy.trans hx)
  have htt := trace_test hn hr' (by omega) ha hp.le hp' hd hm ht hu hv (hL.trans he)
  obtain ⟨hl,hz⟩ := inflation hj hp hnM hb (toll_nn hq.le B)
    (hcost'.trans (add_le_add_left (hcost.trans hM) _))
  have hw := protected_price hn ha hr' htt (by positivity) hl
  have hsub : avoids A B ⊆ avoids A F := by
    intro X hX
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨h₁,hs X fun E he' => h₂ E (hB he')⟩
  refine le_trans ?_ (hw.trans (Nat.cast_le.mpr (card_le_card hsub)))
  exact mul_le_mul_of_nonneg_right (sub_le_sub (Real.exp_le_exp.mpr (neg_le_neg hz)) le_rfl) (by positivity)

end
end Typical.Survival
