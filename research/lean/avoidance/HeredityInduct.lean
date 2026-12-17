import HereditySize
import SquareClock

/-!
# Induction below the prescribed loss ceiling
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


theorem base (hr : ranked H W k) (hk : k ≤ j) (hj : 12 ≤ j)
    (hm : 0 < M) (hq : 0 < q) (ht : p/2 ≤ t) (hp : 512*j*q ≤ p)
    (i : ℕ) : Goal H W t p q M (allowance M i) := by
  have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have ht' : 0 ≤ t := by linarith
  have hr' : ranked H W j := fun E he =>
    ⟨(hr E he).1,(hr E he).2.1,(hr E he).2.2.trans hk⟩
  obtain ⟨G,hg,hc⟩ := Square.reserve hq hj hp ht hr'
  have hd := D_nn ht' hr.base.empty_ok W
  have hh : 3 ≤ allowance M i := le_add_of_nonneg_right (by positivity)
  refine ⟨G,hg,(min_le_right ..).trans ?_⟩
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hp']
  rw [mul_comm]
  exact hc.trans (by gcongr)

theorem lower (hr : ranked H W k) (hk : (k:ℝ) ≤ M) (hj : 12 ≤ j)
    (hm : (j:ℝ) ≤ M) (hM : 1024 ≤ M) (he : M^4 = 2^j)
    (hq : 0 < q) (hp : 512*j*q ≤ p) (ha : 512*q ≤ a)
    (hb : (m:ℝ) ≤ M) (hn : (k:ℝ) < (rateStep j)^m)
    (ht : p/2 + (m:ℝ) * ((↑(4*j:ℕ):ℝ)*a) ≤ t) (ht' : t ≤ 1) :
    Goal H W t p q M (allowance M m) := by
  have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hm' : 0 < M := by linarith
  have ha' : 0 < a := by linarith
  induction m generalizing H k t with
  | zero =>
    rw [pow_zero] at hn
    have hk' : k < 1 := by exact_mod_cast hn
    exact base hr (by omega) hj hm' hq (by simpa using ht) hp _
  | succ m ih =>
    let c := (↑(4*j:ℕ):ℝ)*a
    have hc : 0 ≤ c := by unfold c;positivity
    have ht₁ : p/2 + (m:ℝ)*c+c ≤ t := by
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at ht
      exact ht
    have ht₂ : p/2 ≤ t-c := by linarith [show 0 ≤ (m:ℝ)*c by positivity]
    by_cases hl : k ≤ j
    · exact base hr hl hj hm' hq (by linarith) hp _
    obtain ⟨s,hs,_,hd,hle⟩ := drop_ok (by omega : 0 < k) (show 2 ≤ j by omega)
    rw [pow_succ] at hn
    have hh := lt_of_mul_lt_mul_right (hle.trans_lt hn) (step_pos _).le
    rw [Nat.cast_succ] at hb
    have hi : (m:ℝ) ≤ M := by linarith
    have hi' : ∀ A : Graph V, ranked A W s → Goal A W (t-c) p q M (allowance M m) :=
      fun A hA => ih hA ((Nat.cast_le.mpr hs.le).trans hk) hi hh
        (by change p/2 + (m:ℝ)*c ≤ t-c;linarith) (by linarith)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := space hM hk hm he
    have hh' := room hm' hi hp' ht₂ hq.le (by omega : j ≤ k) h₄
    have htu : q ≤ t-c := by
      have hj₀ : (12:ℝ) ≤ j := by exact_mod_cast hj
      linarith [mul_le_mul_of_nonneg_right hj₀ hq.le]
    have hb' := (allowance_range hm' hi).1
    have hh'' := charge_step (by linarith : 0 < t-c) (by linarith) (by omega) (by omega)
      hq.le htu ha hp' hd h₁ hr h₂ h₃ (by linarith : 1 ≤ allowance M m) hi' hh'
    rwa [show (↑(4*j:ℕ):ℝ)*a+(t-c) = t by unfold c; ring] at hh''

end
end Flagship.Containers.Routing.Sprinkle.Heredity
