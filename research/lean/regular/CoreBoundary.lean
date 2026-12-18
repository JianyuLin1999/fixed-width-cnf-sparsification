import CoreMinimum

/-!
# Small conditional boundary and global loss at a single intensity
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

theorem shifted_min (hp : 0 < p) (hh : Based H W)
    (hc : c*p = 2 * D H W p ∅) :
    ∃ K ∈ pool H W, ∃ t, p/2 < t ∧ t ≤ p ∧ ∀ A ∈ pool H W,
      ∀ s ∈ Set.Icc (p/2) p, price K W p t - c*t ≤ price A W p s - c*s := by
  obtain ⟨K,hk,t,⟨ht,ht'⟩,hm⟩ := minimise hp hh c
  rcases ht.eq_or_lt with he|he
  · have hl := (mem_pool.mp hk).1.empty_ok
    have hn := D_nn (by linarith : 0 ≤ t) hl W
    have hb := price_large hp ht hl W
    refine ⟨H,self_pool hh,p,by linarith,le_rfl,?_⟩
    have hmul : c*t = c*(p/2) := by rw [he]
    intro A ha s hs
    exact le_trans (by linarith [price_small hp hh.empty_ok W]) (hm A ha s hs)
  · exact ⟨K,hk,t,he,ht',hm⟩

theorem choose_time (hp : 0 < p) (hh : Based H W) :
    ∃ K t, Refines W K H ∧ Interior K W p t ∧
      D K W t ∅ ≤ 4 * D H W p ∅ ∧
      p * instant K W t ≤ 2 * D H W p ∅ := by
  let c := 2 * D H W p ∅ / p
  have hc : c*p = 2 * D H W p ∅ := div_mul_cancel₀ _ hp.ne'
  have h₀ : 0 ≤ c := div_nonneg (by linarith [D_nn hp.le hh.empty_ok W]) hp.le
  obtain ⟨K,hk,t,ht,ht',hm⟩ := shifted_min hp hh hc
  have hb := (mem_pool.mp hk).1
  have hi : ∀ A ∈ pool H W, price K W p t ≤ price A W p t := by
    intro A ha
    exact (sub_le_sub_iff_right _).mp (hm A ha t ⟨ht.le,ht'⟩)
  refine ⟨K,t,(mem_pool.mp hk).2,refiner hk hi ht ht',?_,?_⟩
  · have h₁ := hm H (self_pool hh) p ⟨by linarith,le_rfl⟩
    have h₂ := mul_le_mul_of_nonneg_left ht' h₀
    linarith [price_large hp ht.le hb.empty_ok W,price_small hp hh.empty_ok W]
  · have hh' : instant K W t - c ≤ 0 :=
      at_minimum ht ht' (rate hb (by linarith) p c) (fun _ hx => hm K hk _ hx)
    linarith [mul_le_mul_of_nonneg_left (sub_nonpos.mp hh') hp.le]

def blockedProb (K : Graph V) (W : Finset V) (t : ℝ) (v : V) :=
  law W t (Shadow.stops K v) / accept W t (Legal K)

theorem Interior.sum (hi : Interior K W p t) (hp : 0 < p) :
    ∑ v ∈ W, blockedProb K W t v = instant K W t := by
  have ht : 0 < t := by linarith [hi.first]
  have h₁ : 0 < accept W t (Legal K) :=
    (log_okay (fun E he => (hi.base E he).1) ht.le W).1
  unfold blockedProb
  rw [←sum_div,Shadow.instant_eq hi.base ht,mul_div_cancel_left₀ _ h₁.ne']

end
end Flagship.Containers.Routing.Regular
