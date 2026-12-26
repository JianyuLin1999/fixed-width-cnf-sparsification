import FiberAvailability
import SpectrumStrict

/-!
# The availability test in continuous time at a common vertex price
-/
namespace Flagship.Containers.Routing.Delay
open Finset Function Fragments Real
open Profile Pivotal Precision Precision.Spectrum
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {w : V → ℝ} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z M T L u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def score (W : Finset V) (H : Graph V) (w : V → ℝ) (s : ℝ) (X : Finset V) :=
  (mean W w s (fun Y => okay H (X ∪ Y)))^96

def drift (W : Finset V) (H : Graph V) (w : V → ℝ) (s : ℝ) :=
  ∑ i ∈ W, w i * (score W H w s ∅ - score W H w s {i})

theorem score_zero (W : Finset V) (H : Graph V) (w : V → ℝ) (s : ℝ) :
    score W H w s ∅ = survive H W w s ^ 96 := by
  simp [score,survive]

omit [DecidableEq V] in
theorem scale_bill (hr : ranked H W r) (ht : Heavy q T H)
    (hq : 0 ≤ q) (hc : 0 < c) (hu : c ≤ 1) :
    Heavy (q*c) (c^r*T) H := by
  intro G hg
  refine (mul_le_mul_of_nonneg_left (ht G hg) (by positivity : 0 ≤ c^r)).trans ?_
  rw [bill_sum,bill_sum,mul_sum]
  apply sum_le_sum
  intro F hf
  obtain ⟨_,E,he,hs⟩ := hg.2 F hf
  have hh := (card_le_card hs).trans (hr _ he).2.2
  rw [mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc.le hu hh) (by positivity)

theorem ordinary_score (W : Finset V) (H : Graph V) (q s : ℝ) (X : Finset V) :
    score W H (fun _ => q) s X = Fibers.chance W (1-exp (-(s*q))) H X ^ 96 := by
  have he (f : Finset V → ℝ) :
      mean W (fun _ => q) s f = Vertex.avg W (Vertex.ray (1-exp (-(s*q)))) f := by
    induction W using Finset.induction_on generalizing f with
    | empty => simp [mean,Profile.line]
    | @insert i W hi ih =>
      rw [insert_mean hi,Vertex.avg_insert hi,Vertex.ray_apply,ih,ih,sub_sub_cancel]
  rw [score,he,Fibers.chance]
  congr 1
  exact Vertex.avg_congr (fun Y _ => by rw [union_comm]) _

theorem room (hs : Erasure.scale r ≤ s) (hq : 0 < q) :
    Erasure.scale r*(q*exp (-(s*q))) ≤ 1-exp (-(s*q)) := by
  have he := add_one_le_exp (s*q)
  have hh := mul_le_mul_of_nonneg_right he (exp_pos (-(s*q))).le
  rw [←exp_add,add_neg_cancel,exp_zero] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hs
    (show 0 ≤ q*exp (-(s*q)) by positivity)]

theorem ordinary_drift (hr : ranked H W r) (ht : Heavy q T H)
    (hq : 0 < q) (hs : Erasure.scale r ≤ s) :
    exp (-(s*q))^r * T * score W H (fun _ => q) s ∅ ≤
      drift W H (fun _ => q) s := by
  let c := exp (-(s*q))
  let p := 1-c
  have hc : 0 < c := exp_pos _
  have h₀ := (Erasure.scale_pos r).trans_le hs
  have hu : c < 1 := exp_lt_one_iff.mpr (by exact neg_neg_of_pos (mul_pos h₀ hq))
  have hp : 0 < p := sub_pos.mpr hu
  have hp' : p < 1 := sub_lt_self _ hc
  have he := Fibers.static hr (scale_bill hr ht hq.le hc hu.le)
    (mul_pos hq hc) (room hs hq) hp'
  change (1-p)*(c^r*T) ≤ q*c * ∑ i ∈ W, (1-Fibers.avail W p H i ^ 96) at he
  rw [show 1 - p = c by unfold p; ring,mul_comm q,mul_assoc] at he
  have hb := le_of_mul_le_mul_left he hc
  refine (mul_le_mul_of_nonneg_right hb
    (show 0 ≤ score W H (fun _ => q) s ∅ from by unfold score; positivity)).trans ?_
  rw [drift,mul_sum,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  have hn := Fibers.initial_pos hp hp' hr.base
  rw [ordinary_score,ordinary_score,mul_assoc,sub_mul,one_mul,Fibers.avail,div_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ hn.ne')]

end
end Flagship.Containers.Routing.Delay
