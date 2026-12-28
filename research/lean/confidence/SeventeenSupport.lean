import SeventeenTri
import SeventeenJointPay
import SeventeenSixHits
import SeventeenCubeCount
import TraceWindow

/-!
# Restriction and purchases of trace classes
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

theorem omissions_inside (hs : Q ⊆ J) (v : V) :
    omissions f Q v = Q ∩ omissions f J v := by
  ext i
  simp only [mem_omissions,mem_inter]
  exact ⟨fun hi => ⟨hi.1,hs hi.1,hi.2⟩,fun hi => ⟨hi.1,hi.2.2⟩⟩

theorem Sides.full_paid (hp : RowAt f Q P) (hi : i ∈ Q) (hn : i ∉ P) :
    ((living W f Q).filter fun v => omissions f Q v = P) ⊆ f i \ core W f Q := by
  intro v hv
  obtain ⟨_,he⟩ := mem_filter.mp hv
  obtain ⟨j,hj⟩ := hp.ne
  have hm := mem_omissions.mp (show j ∈ omissions f Q v by rwa [he])
  exact mem_sdiff.mpr ⟨by_contra fun h => hn (he ▸ mem_omissions.mpr ⟨hi,h⟩),
    fun h => hm.2 (core_in hm.1 h)⟩

variable {D : Finset (Finset I)}

/-- A label buys exactly three of the six classes. -/
theorem Sides.bought_three (hd : D.card = 6)
    (hr : ∀ A ∈ D, RowAt f Q A ∧ A.card = 4) (hc : ∀ A ∈ D, Q \ A ∈ D)
    (hi : i ∈ Q) : (D.filter fun A => i ∉ A).card = 3 := by
  have h : (D.filter fun A => i ∈ A).card = (D.filter fun A => i ∉ A).card := by
    refine card_bij' (fun A _ => Q \ A) (fun A _ => Q \ A) ?_ ?_ ?_ ?_
    · intro A ha
      obtain ⟨ha,hm⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hc A ha,fun hh => (mem_sdiff.mp hh).2 hm⟩
    · intro A ha
      obtain ⟨ha,hm⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hc A ha,mem_sdiff.mpr ⟨hi,hm⟩⟩
    · exact fun A ha => Finset.sdiff_sdiff_eq_self (hr A (mem_filter.mp ha).1).1.sub.1
    · exact fun A ha => Finset.sdiff_sdiff_eq_self (hr A (mem_filter.mp ha).1).1.sub.1
  have := card_filter_add_card_filter_not (s:=D) (fun A => i ∈ A)
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
