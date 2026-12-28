import SeventeenFees

/-!
# Charging small traces against the two singleton cells
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace SixChoice
variable {S : Finset I} {x y u v c d : I}

private theorem two_points (hx : x ∈ A) (hy : y ∈ A) :
    edgeFee {x} y S + edgeFee {y} x S ≤ (S ∩ A).card := by
  by_cases h : x ∈ S
  · by_cases h' : y ∈ S
    · simp [edgeFee,h,h']
    have hp := card_pos.mpr (show (S ∩ A).Nonempty from ⟨x,mem_inter.mpr ⟨h,hx⟩⟩)
    simpa [edgeFee,h,h'] using hp
  by_cases h' : y ∈ S
  · have hp := card_pos.mpr (show (S ∩ A).Nonempty from ⟨y,mem_inter.mpr ⟨h',hy⟩⟩)
    simpa [edgeFee,h,h'] using hp
  simp [edgeFee,h,h']

theorem small_charge (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ B)
    (hu : u ∈ (Q \ A) ∩ (Q \ B)) (hv : v ∈ (Q \ A) ∩ (Q \ B))
    (hc : c ∈ A \ B) (hd : d ∈ B \ A) (hs : S.card ≤ 2) :
    edgeFee {x} y S + edgeFee {y} x S + edgeFee {u} v S + edgeFee {v} u S ≤
    paidFee c S + paidFee d S := by
  have h₁ := two_points (S:=S) hx hy
  rw [←inter_assoc] at h₁
  have h₂ := two_points (S:=S) hu hv
  have h₂' : S ∩ ((Q \ A) ∩ (Q \ B)) ⊆ (S \ A) \ B := by
    intro i hi
    obtain ⟨hi,hh⟩ := mem_inter.mp hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hh
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,(mem_sdiff.mp ha).2⟩,(mem_sdiff.mp hb).2⟩
  have h₃ : 1 ≤ ((S ∩ A) \ B).card + paidFee c S := by
    by_cases h : c ∈ S
    · obtain ⟨ha,hb⟩ := mem_sdiff.mp hc
      have := card_pos.mpr (show ((S ∩ A) \ B).Nonempty from
        ⟨c,mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,ha⟩,hb⟩⟩)
      omega
    simp [paidFee,h]
  have h₄ : 1 ≤ ((S \ A) ∩ B).card + paidFee d S := by
    by_cases h : d ∈ S
    · obtain ⟨hb,ha⟩ := mem_sdiff.mp hd
      have := card_pos.mpr (show ((S \ A) ∩ B).Nonempty from
        ⟨d,mem_inter.mpr ⟨mem_sdiff.mpr ⟨h,ha⟩,hb⟩⟩)
      omega
    simp [paidFee,h]
  have := h₂.trans (card_le_card h₂')
  have := card_sdiff_add_card_inter S A
  have := card_sdiff_add_card_inter (S ∩ A) B
  have := card_sdiff_add_card_inter (S \ A) B
  omega

end SixChoice

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
