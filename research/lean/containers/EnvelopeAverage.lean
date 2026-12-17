import EnvelopeBill

/-!
# The expected price at a step of the descending schedule
-/
namespace Flagship.Containers.Routing.Envelope
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def charge (H : Graph V) (W X : Finset V) (t p M q : ℝ) (s : ℕ) :=
  if debt H W t p X ≤ M*(p/q) then bill q (remain H (low H W X t p s) X) else 0

theorem restrict (a : ℝ) (H : Graph V) (W : Finset V)
    (f : Finset V → ℝ) :
    law W a (fun X => score H W t p X * f X) =
    (∑ X ∈ inputs H W, weight H W a t p X * f X) / Real.exp a^W.card := by
  rw [law,op,inputs,sum_filter]
  congr 1
  refine sum_congr rfl fun X _ => ?_
  by_cases hh : Legal H X
  · simp only [if_pos hh,weight,mul_assoc]
  · simp [if_neg hh,score,val_zero hh]

theorem invoice (hp : 0 < p) (ht : p/2 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1)
    (hq : 0 < q) (hv : 8192*q ≤ p) (ha : 0 ≤ a) (hk : 2 ≤ k)
    (hr : ranked H W k) (hm : j*(k-s-1) ≤ k) (hh : 512*M ≤ 2^j*k)
    (hy : Y ∈ window H W t p (M*(p/q)+4*k)) :
    ∑ u ∈ book H W Y t p (k-s), weight H W a t p Y * ((1/128:ℝ)^k * q^u.1.card) ≤
      weight H W a t p Y * (2*(1/2:ℝ)^k*(q/p)*debt H W t p Y) := by
  have h₀ : 0 ≤ t := by linarith
  have h₁ := weight_nn ha h₀ hp H W Y
  have hd : 0 ≤ debt H W t p Y := loss_nn (by positivity) (by linarith) _ _ _
  refine (estimate hq.le hp h₀ ha hr hm (fits hp ht ht' hu hq hv hh hy)).trans ?_
  have h := price_gate hp ht (ht'.trans hu) (mem_filter.mp (mem_filter.mp hy).1).2 hq.le W
  calc
    _ ≤ (1/16:ℝ)^k*(weight H W a t p Y * (128*(q/p)*debt H W t p Y)) := by gcongr
    _ = weight H W a t p Y * ((128*(1/16:ℝ)^k)*(q/p)*debt H W t p Y) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (factor hk) (by positivity)) hd) h₁

theorem average (hp : 0 < p) (ht : p/2 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1)
    (hq : 0 < q) (hv : 8192*q ≤ p) (ha : 262144*q ≤ a) (hk : 2 ≤ k) (hs : k ≤ 2*s)
    (hr : ranked H W k) (hm : j*(k-s-1) ≤ k) (hh : 512*M ≤ 2^j*k) :
    law W a (fun X => score H W t p X * charge H W X t p M q s) ≤
    (2*(1/2:ℝ)^k*(q/p))*law W a (fun Y => score H W t p Y * debt H W t p Y) := by
  let b := 2*(1/2:ℝ)^k*(q/p)
  have he : (fun Y => b * (score H W t p Y * debt H W t p Y)) =
      (fun Y => score H W t p Y * (b * debt H W t p Y)) := by funext;ring
  have h₀ : 0 ≤ t := by linarith
  have ha' : 0 ≤ a := by linarith
  rw [←law_scale W a b,he,restrict,restrict]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he' : ∑ X ∈ inputs H W, weight H W a t p X * charge H W X t p M q s =
      ∑ X ∈ window H W t p (M*(p/q)), weight H W a t p X *
        bill q (remain H (low H W X t p s) X) := by
    simp only [charge,window,sum_filter,mul_ite,mul_zero]
  rw [he']
  refine (dispatch hp h₀ hq.le ha hs hr _).trans ?_
  refine (sum_le_sum (s:=window H W t p (M*(p/q)+4*k))
    (g:=fun Y => weight H W a t p Y * (b * debt H W t p Y)) (fun Y hy =>
    invoice hp ht ht' hu hq hv ha' hk hr hm hh hy)).trans ?_
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Y _ _ => ?_
  have h₁ := weight_nn ha' h₀ hp H W Y
  have hd : 0 ≤ debt H W t p Y := loss_nn (by positivity) (by linarith) _ _ _
  unfold b;positivity

end
end Flagship.Containers.Routing.Envelope
