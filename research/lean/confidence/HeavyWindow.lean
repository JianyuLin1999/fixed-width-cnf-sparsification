import HeavyNestLimit
import PeakPolynomial

/-!
# A single comparison valid for growing rank and growing light count

The lower example has one point of weight T and all other weights one.
The loss bound uses only d, the bound on light points per edge.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real Spectrum Filter Topology
open scoped Classical
noncomputable section
variable {t T x : ℝ} {r d h : ℕ}

theorem window_error (ht : 0 < t) (hT : 0 < T) (hu : T ≤ 1)
    (hd : 1 ≤ d) (hr : d ≤ r) (hh : 12 ≤ h) (hb : d ≤ 2^h) :
    let gap := sSup (lightValues r d t T) - (1 - (1-exp (-t))^(r-1)*(1-exp (-(t*T))))
    0 ≤ gap ∧ gap ≤ exp (4*delay h - t) := by
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, d = i+1 := ⟨d-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, r = k+(i+1) := ⟨r-(i+1),by omega⟩
  let z := 1-exp (-t)
  have hz : 0 ≤ z := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hz' : z ≤ 1 := sub_le_self _ (exp_pos _).le
  have h₁ := box_lower ht hT.le hu i false
  have h₂ : worst (i+1) T t false ≤ exp (-(t*T)) + exp (4*delay h-t) :=
    dominate hd hT ht false fun _ _ _ hq ha hc =>
      polynomial (fun _ => hq) hh ha hb hc ht.le
  have h₃ : exp (-(t*T)) ≤ 1 - (1-exp (-(t*T)))*z^i := by
    have he : 0 ≤ 1-exp (-(t*T)) := sub_nonneg.mpr
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hT.le)))
    linarith only [mul_le_of_le_one_right he (pow_le_one₀ (n:=i) hz hz')]
  let e := worst (i+1) T t false - (1 - (1-exp (-(t*T)))*z^i)
  have hlo : 0 ≤ e := sub_nonneg.mpr h₁
  have hhi : e ≤ exp (4*delay h-t) := by unfold e; linarith only [h₂,h₃]
  dsimp only
  rw [light_sup ht hT hu hd k false,show k+(i+1)-1 = k+i by omega,pow_add]
  have he : 1 - z^k*(1-worst (i+1) T t false) -
      (1-z^k*z^i*(1-exp (-(t*T)))) = z^k * e := by unfold e; ring
  rw [he]
  exact ⟨mul_nonneg (pow_nonneg hz k) hlo,
    (mul_le_of_le_one_left hlo (pow_le_one₀ hz hz')).trans hhi⟩

end
end Flagship.Containers.Routing.Precision.Heavy
