import HeredityClock

/-!
# Capped exponential estimate for arbitrary rank and unbounded neighborhoods
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


theorem ceiling (hl : 16 ≤ l) (hq : 0 < q)
    (hp : 524288*(l:ℝ)^3*q ≤ p) (hp' : p ≤ 1)
    (hr : ranked H W (2^(l^3)*2^l)) :
    Goal H W p p q (2^l) 4 := by
  let j := 4*l
  let i := (2*j)*(l+1)
  let M := (2:ℝ)^l
  let a := p/(4*(l:ℝ)^3)
  let t := p - (↑(l^3:ℕ):ℝ)*a
  have hl₀ : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  have ha₀ : 0 < a := by unfold a;positivity
  have hM : 0 < M := by unfold M;positivity
  have hj : 12 ≤ j := by unfold j;omega
  obtain ⟨h₁,h₂,h₃,_,h₄⟩ := clock_size hl (show j=4*l from rfl) (show i=2*j*(l+1) from rfl)
  obtain ⟨hu,ha,hb,ht⟩ := clock_time hl (show j=4*l from rfl) (show i=2*j*(l+1) from rfl) hq hp
    (show a = _ from rfl)
  have ht' : t ≤ 1 := (sub_le_self _ (by positivity)).trans hp'
  have ht₀ : 0 ≤ t := le_trans (by positivity) ht
  have hj' : (j:ℝ) ≤ M := by unfold M;exact_mod_cast h₂
  have hM' : 1024 ≤ M := by unfold M;exact_mod_cast h₃
  have hM₁ : M^4 = 2^j := by unfold j M;rw [←pow_mul,mul_comm]
  have hi : (i:ℝ) ≤ M := by unfold M;exact_mod_cast (show i ≤ 2^l by omega)
  have hi' : (↑(i+l^3:ℕ):ℝ) ≤ M := by unfold M;exact_mod_cast h₄
  have he : ((2^l:ℕ):ℝ) = M := by unfold M;push_cast;rfl
  have hn : ((2^l:ℕ):ℝ) < (rateStep j)^i :=
    clock_budget (by omega) (show 2^l < 2^(l+1) by rw [pow_succ];omega)
  have hh : ∀ A : Graph V, ranked A W (2^l) → Goal A W t p q M (allowance M i) :=
    fun A hA => lower hA he.le hj hj' hM' hM₁ hq hu (le_refl (512*q)) hi hn ht ht'
  obtain ⟨G,hg,hc⟩ := doubles hr hM he.ge hq hp₀ ha ht₀ hb hh
  rw [show (↑(l^3:ℕ):ℝ)*a+t = p by unfold t;ring] at hc
  have hd := D_nn hp₀.le hr.base.empty_ok W
  exact ⟨G,hg,hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (allowance_range hM hi').2 (by positivity)) hd)⟩

theorem comparison (hl : 16 ≤ l) (hq : 0 < q)
    (hp : 524288*(l:ℝ)^3*q ≤ p) (hp' : p ≤ 1)
    (hr : ranked H W (2^(l^3)*2^l))
    (hd : 8*D H W p ∅ ≤ 2^l) :
    ∃ G, Covers G H ∧ p*bill q G ≤ 4*q*D H W p ∅ := by
  obtain ⟨G,hg,hc⟩ := ceiling hl hq hp hp' hr
  have hl₀ : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  refine ⟨G,hg,?_⟩
  rcases min_le_iff.mp hc with h|h
  · have hh : 0 < q/p := by positivity
    linarith [mul_le_mul_of_nonneg_right hd hh.le,show 0 < 2^l*(q/p) by positivity]
  · rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hp₀,mul_comm] at h
    exact h

end
end Flagship.Containers.Routing.Sprinkle.Heredity
