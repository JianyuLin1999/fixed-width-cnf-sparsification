import DelaySpectrum
import DelayEdge

/-!
# The least additive delay as a function of rank and time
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

def values (r : ℕ) (t : ℝ) : Set ℝ :=
  {x | ∃ T, 0 < T ∧ x = t + log (worst r T t false) / T}

def delay (r : ℕ) (t : ℝ) := sSup (values r t)

theorem possible (r : ℕ) (t : ℝ) : (values r t).Nonempty := ⟨_,1,one_pos,rfl⟩

theorem value_bound (hr : 1 ≤ r) (ht : 0 < t) (hT : 0 < T) (d : ℝ) :
    t + log (worst r T t false) / T ≤ d ↔
      worst r T t false ≤ exp (-((t-d)*T)) := by
  have hp := (exp_pos _).trans_le (advantage hr ht hT false)
  rw [←log_le_iff_le_exp hp,←le_sub_iff_add_le',div_le_iff₀ hT]
  rw [←neg_mul,neg_sub]

theorem upper (hr : 1 ≤ r) (ht : 0 < t) :
    min t (allowance r) ∈ upperBounds (values r t) := by
  rintro _ ⟨T,hT,rfl⟩
  exact (value_bound hr ht hT _).mpr (spectrum hr hT.le ht false)

theorem best (hr : 1 ≤ r) (ht : 0 < t) (d : ℝ) (strict : Bool) :
    delay r t ≤ d ↔ ∀ T : ℝ, 0 < T → worst r T t strict ≤ exp (-((t-d)*T)) := by
  have hb : BddAbove (values r t) := ⟨_,upper hr ht⟩
  constructor
  · intro h T hT
    rw [conventions hr hT ht strict false]
    exact (value_bound hr ht hT d).mp ((le_csSup hb ⟨T,hT,rfl⟩).trans h)
  intro h
  refine csSup_le (possible r t) ?_
  rintro _ ⟨T,hT,rfl⟩
  rw [value_bound hr ht hT,conventions hr hT ht false strict]
  exact h T hT

theorem unit_lower (hr : 1 ≤ r) (ht : 0 < t) :
    exp t * worst r 1 t false ≤ exp (delay r t) := by
  refine (mul_le_mul_of_nonneg_left
    ((best hr ht (delay r t) false).mp le_rfl 1 one_pos) (exp_pos _).le).trans ?_
  rw [←exp_add,mul_one,exp_le_exp]
  linarith

theorem order (hr : 2 ≤ r) (ht : 0 < t) :
    min t (log r)/2 ≤ delay r t ∧ delay r t ≤ min t (allowance r) := by
  have hv : 1 ≤ r := by omega
  exact ⟨exp_le_exp.mp ((sharp_order hr ht false).trans (unit_lower hv ht)),
    csSup_le (possible r t) (upper hv ht)⟩

theorem single (ht : 0 < t) : delay 1 t = 0 := by
  apply le_antisymm
  · rw [best (by decide) ht _ false]
    intro T hT
    refine csSup_le (available (by decide) hT ht false) ?_
    rintro _ ⟨W,H,p,q,hq,hp,hp',he,hr,hc,_,rfl⟩
    have hb := Erasure.pins_bound hr hq hp hp' (x:=T)
      (fun G hg => by rw [bill_sum]; exact hc G hg)
    rw [sub_zero,←he,div_mul_eq_mul_div]
    exact hb
  have he := (mul_le_mul_of_nonneg_left (advantage (le_refl 1) ht one_pos false)
    (exp_pos _).le).trans (unit_lower (le_refl 1) ht)
  rwa [mul_one,←exp_add,add_neg_cancel,exp_le_exp] at he

end
end Flagship.Containers.Routing.Delay
