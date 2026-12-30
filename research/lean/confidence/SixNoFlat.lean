import SixStar

/-!
# At least five labels occur in one proper trace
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

theorem no_flats (b : a.Flats P) : False := by
  obtain ⟨i,hi,ht⟩ := b.peak
  obtain ⟨hd,hd'⟩ := b.degree hi
  obtain ⟨A,ha,he⟩ := b.some_four
  have hc := (a.un P A).trans (b.fee ha he).le
  have hm := a.maximum b.small
  have hl := b.low
  have hu := b.high
  rcases show P.card = 12 ∨ P.card = 13 by omega with e|e
  · have hz := b.bound.1 e
    obtain ⟨hn,hn'⟩ := hd' e
    rw [e] at hm ht hc
    push_cast at hm ht hc
    have hm' : 0 ≤ a.β P - 7/4 := by linarith only [hc,hz]
    have cap : ∑ R ∈ a.incident P i, a.u P R ≤ 5 * (a.β P - 7/4) + 1/4 := by
      by_cases h₆ : (a.incident P i).card = 6
      · obtain ⟨S,hs,hl⟩ := hn' h₆
        have h := a.class_cap (m:=5) (D:=(a.incident P i).erase S)
          (by rw [card_erase_of_mem hs,h₆]) hm' (P:=P)
          (fun _ h => (b.per_site (mem_erase.mp h).2).le)
        rw [← add_sum_erase _ _ hs]
        push_cast at h
        linarith only [h,hl]
      have h := a.class_cap (m:=5) (D:=a.incident P i) (by omega) hm' (P:=P)
        (fun _ h => (b.per_site h).le)
      push_cast at h
      linarith only [h]
    linarith only [cap,ht,hm,hz]
  have h := a.class_cap hd hc (P:=P) (fun R hr =>
    (b.fee (a.mem_incident.mp hr).1 (a.mem_incident.mp hr).2.1).le)
  rw [e] at hm ht h
  push_cast at hm ht h
  linarith only [ht,hm,h,b.bound.2 e]

theorem five_trace (hp : a.row a.J P) (hl : 12 ≤ P.card)
    (hm : a.bounded P.card) : ∃ A, a.row P A ∧ 5 ≤ A.card := by
  by_contra! hs
  have h : ∀ R, a.row P R → R.card ≤ 4 := fun R hr => Nat.le_of_lt_succ (hs R hr)
  have hx := a.price hp (b:=P.card) fun R hr _ => hm R hr
  rw [a.size] at hx
  have hu : P.card ≤ 13 := by
    by_contra! hn
    obtain ⟨A,ha,hm⟩ := a.largest (show 1 < P.card by omega)
    have h₁ := a.price ha (b:=A.card) fun R hr _ => hm R hr
    have h₂ : (14:ℝ) ≤ P.card := by exact_mod_cast hn
    have h₃ := card_pos.mpr ha.ne
    have h₄ := h A ha
    have h₅ := a.split ha.sub.1
    have h₆ := a.small hp
    interval_cases he : A.card <;> push_cast at h₁
    · linarith only [h₁,h₂,h₅,h₆,a.nonnegative ha.ne]
    · linarith only [h₁,h₂,h₅,h₆,a.nonnegative ha.ne]
    · linarith only [h₁,h₂,h₅,h₆,a.two (ha.sub.1.trans hp.sub.1) he.ge]
    · linarith only [h₁,h₂,h₅,h₆,a.two (ha.sub.1.trans hp.sub.1) (by omega)]
  refine a.no_flats ⟨hp.sub.1,hl,hu,⟨?_,?_⟩,h⟩ <;> intro e <;> rw [e] at hx <;>
    push_cast at hx <;> linarith only [hx,a.split hp.sub.1,a.cap]

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
