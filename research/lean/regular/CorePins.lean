import CoreTransfer

/-!
# The price of singleton terms of a link
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

theorem Interior.vacancy (hi : Interior K W p t) (hp : 0 < p) (v : V) :
    blockedProb K W t v = 1 - admission K W t {v} := by
  have ht : 0 < t := by linarith [hi.first]
  have hz := Z_pos ht.le hi.base.empty_ok W
  rw [start] at hz
  rw [blockedProb,admission,start,Sprinkle.Z]
  simp only [funext (Shadow.stop_cost K v),Shadow.split_mean,
    singleton_union,accept,show testFn (Legal K) = okay K from rfl,sub_div,div_self hz.ne']

theorem Interior.active (hi : Interior K W p t) (hp : 0 < p)
    (hv : 2 * blockedProb K W t v < 1) : Legal K {v} := by
  by_contra h
  rw [hi.vacancy hp,admission,Z_zero h,zero_div] at hv
  linarith

theorem Interior.pins (hi : Interior K W p t) (hp : 0 < p)
    (hv : 2 * blockedProb K W t v < 1) :
    (p/8)*(newBlocks K W {v}).card ≤ 2 * blockedProb K W t v := by
  have ht : 0 < t := by linarith [hi.first]
  have ha := hi.active hp hv
  have h := hi.admit_upper hp.le ({v} : Finset V)
  have hm : admission K W (p/8) {v} ^ 2 ≤ 1 := by
    exact pow_le_one₀ (admit_min (by positivity) ha W).le
      (admit_max (by positivity) hi.base.empty_ok W _)
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
    (p/8*(newBlocks K W {v}).card)) (admit_min ht.le ha W).le
  rw [hi.vacancy hp] at hv ⊢
  have h₂ : 0 ≤ p/8*(newBlocks K W {v}).card := by positivity
  linarith [mul_le_mul_of_nonneg_right hv.le h₂]

end
end Flagship.Containers.Routing.Regular
