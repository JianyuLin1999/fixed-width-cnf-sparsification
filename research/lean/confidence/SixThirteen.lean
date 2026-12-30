import SixEightTests
import SixLargeMeet

/-!
# Missing incidences at a maximum of thirteen
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

theorem max_mass (hm : a.bounded 13) :
    21 * (a.β a.J + a.z a.J) - 198 < a.amount := by
  have h : (a.J.card:ℝ) * a.β a.J ≤ 12 * (a.β a.J + a.z a.J) + a.amount := by
    rw [a.entries,a.total,amount,a.class_sum,amt,a.times,a.plus]
    refine a.less fun R hr => ?_
    have ht := hm R hr
    by_cases he : R.card = 13
    · norm_num [hr,he]
    have h : (R.card:ℝ) ≤ 12 := by exact_mod_cast (show R.card ≤ 12 by omega)
    simp [he,h]
  rw [a.size] at h
  push_cast at h
  linarith only [h,a.cap]

theorem alpha_thirteen (hm : a.bounded 13) : a.β a.J + a.z a.J < 99/10 := by
  have h := a.maximum (A:=a.J) (b:=13) hm
  rw [a.size] at h
  push_cast at h
  linarith only [h,a.cap]

theorem required (hm : a.bounded 13) (hp : P ∈ a.maxima) :
    124/13 + a.u a.J P ≤ a.β a.J + a.z a.J := by
  obtain ⟨hr,he⟩ := a.mem_maxima.mp hp
  have b : a.Wide P := ⟨hr,he.ge,by rw [he];exact hm⟩
  obtain ⟨_,c⟩ := b.choose_axes
  have h := a.price hr (b:=13) fun R hR _ => hm R hR
  rw [a.size,he] at h
  push_cast at h
  linarith only [c.eight he,h,a.split hr.sub.1,a.beta_lower hr]

/-! ## Exclusion of a maximum of thirteen -/

theorem no_thirteen (hm : a.bounded 13) : a.bounded 12 := by
  intro P hp
  by_contra! hn
  have he : P.card = 13 := le_antisymm (hm _ hp) hn
  let u := a.β a.J + a.z a.J - 124/13
  have hu (Q) (hq : Q ∈ a.maxima) : a.u a.J Q ≤ u := by
    unfold u
    linarith only [a.required hm hq]
  have h₀ := (a.un _ _).trans (hu P (a.mem_maxima.mpr ⟨hp,he⟩))
  have h₁ := a.max_mass hm
  have h₂ : 0 < a.amount := by unfold u at h₀; linarith only [h₀,h₁]
  have h₃ : 37 * a.amount ≤ 957 * u := by
    apply a.overlap_bound h₂
    intro Q hq
    obtain ⟨hr,h⟩ := a.mem_maxima.mp hq
    have b : a.Wide Q := ⟨hr,h.ge,by rw [h];exact hm⟩
    exact b.excess_overlap h h₀ hu
  unfold u at h₃
  linarith only [a.alpha_thirteen hm,h₁,h₃]

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
