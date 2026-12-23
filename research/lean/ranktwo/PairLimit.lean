import PairBoxes
import DyadBracket

/-!
# The extremal probability at prescribed price
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}
variable {U : Finset V} {G : Graph V} {p q x δ : ℝ} {n m j : ℕ}
open Precision Profile Real
open scoped FinsetFamily

def values (T t : ℝ) (strict : Bool) : Set ℝ :=
  {y | ∃ (W : Finset ℕ) (H : Graph ℕ) (p q : ℝ), 0 < q ∧ 0 ≤ p ∧ p ≤ 1 ∧ p/q = t ∧
    Bip H W ∧ Costly H (fun _ => q) T ∧
    (strict = true → ∀ G, Hits G H → T < price (fun _ => q) G) ∧
    coin W p (okay H) = y}

def testCurve (m : ℕ) (x t : ℝ) :=
  (1 - (chance t)^2)^m * (1 - chance (t*x)*chance t)

theorem sampled_boxes (ht : 0 < t) (hδ : 0 < δ) (hx : 0 ≤ x) (hu : x < 1)
    (m : ℕ) (strict : Bool) :
    ∃ y ∈ values (m + x) t strict, (1-(chance (t+δ))^2)^m *
      (1-chance (t*x+δ)*chance (t+δ)) ≤ y := by
  obtain ⟨j,n,q,hq,hp,hm,hn,ha,hb⟩ := fine_grid ht hδ hx hu.le
  let u := min (j*q:ℝ) 1
  have hh : x < u := lt_min hm hu
  obtain ⟨U,H,h,hc,he⟩ := copies hq hp (hx.trans hh.le) (min_le_right _ _)
    (min_le_left _ _) hn m
  have hs (G : Graph ℕ) (hg : Hits G H) : m + x < price (fun _ => q) G :=
    (add_lt_add_right hh (m:ℝ)).trans_le (hc G hg)
  refine ⟨_,⟨U,H,t*q,q,hq,(mul_pos ht hq).le,hp.le,mul_div_cancel_right₀ t hq.ne',
    h,fun G hg => (hs G hg).le,fun _ => hs,rfl⟩,?_⟩
  rw [he]
  have h₀ (k : ℕ) : 0 ≤ 1-(1-t*q)^k := sub_nonneg.mpr
    (pow_le_one₀ (sub_pos.mpr hp).le (sub_le_self _ (mul_pos ht hq).le))
  have ha' : 1-(1-t*q)^j ≤ chance (t*x+δ) := sub_le_sub_left ha _
  have hb' : 1-(1-t*q)^n ≤ chance (t+δ) := sub_le_sub_left hb _
  have h1 := Dyad.box_nonnegative 2 (add_pos ht hδ).le
  have h2 : 1-(chance (t+δ))^2 ≤ 1-(1-(1-t*q)^n)^2 :=
    sub_le_sub_left (pow_le_pow_left₀ (h₀ _) hb' _) _
  have hn' : 0 ≤ 1-chance (t*x+δ)*chance (t+δ) := sub_nonneg.mpr
    (mul_le_one₀ (chance_top _).le (chance_nn (by positivity)) (chance_top _).le)
  exact mul_le_mul (pow_le_pow_left₀ h1 h2 m)
    (sub_le_sub_left (mul_le_mul ha' hb' (h₀ _) ((h₀ _).trans ha')) _) hn'
    (pow_nonneg (h1.trans h2) _)

end
end Flagship.Containers.Routing.Pair
