import ThirtyThreeSpectrum

/-!
# Two sets of demands and one repeated label
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B N R S : Finset I} {i j k : I}

namespace QuadDozen

/-- A donor paying the extra demand at i has correspondingly less room
for other charges. The two sets of labels may overlap. -/
theorem bill (a : Family W w f T) (hq : RowAt f J Q)
    (ha : A ⊆ J \ Q) (hb : B ⊆ J \ Q) (hi : i ∈ J \ Q) {b c : ℕ}
    (hu : ∀ S, RowAt f J S → Disjoint Q S →
      (A ∩ S).card + (B ∩ S).card + (if i ∈ S then c else 0) ≤ b) :
    (A.card:ℝ) + B.card + c ≤ b * extra W w f J Q := by
  have h₁ := a.count hq (ha.trans sdiff_subset)
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ha h')).2 h)
  have h₂ := a.count hq (hb.trans sdiff_subset)
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hb h')).2 h)
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have h₃ : 1 ≤ mass w (pool W f J Q \ f i) := by
    rw [pool_charge hi]
    exact a.charge hq hi hn
  have h₄ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) c)
  rw [mul_one] at h₄
  refine (add_le_add (add_le_add h₁ h₂) h₄).trans ?_
  have ht : pool W f J Q \ f i = (pool W f J Q).filter fun v => v ∉ f i := by ext;simp
  rw [ht,show extra W w f J Q = mass w (pool W f J Q) from rfl,
    mass,mass,sum_filter,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨hr,hd⟩ := hq.neighbor hv
  have hs : ((A ∩ omissions f J v).card:ℝ) + (B ∩ omissions f J v).card +
      (if i ∈ omissions f J v then (c:ℝ) else 0) ≤ b := by
    exact_mod_cast hu _ hr hd
  have hh := mul_le_mul_of_nonneg_left hs (a.pos v)
  by_cases hh' : v ∈ f i <;> simp [hi,hh'] at hh ⊢ <;> linarith only [hh]

/-- Counting all seventeen points with one of them repeated forces a
twelve-row containing the repeated point. -/
theorem through (a : Family W w f T) (hq : RowAt f J Q)
    (hn : (J \ Q).card = 17) (hx : extra W w f J Q < 3/2)
    (hu : ∀ P, RowAt f J P → Disjoint Q P → P.card ≤ 12)
    (hi : i ∈ J \ Q) :
    ∃ P, RowAt f J P ∧ Disjoint Q P ∧ P.card = 12 ∧ i ∈ P := by
  by_contra! h
  have hh := bill a hq (Subset.rfl : J \ Q ⊆ J \ Q) (empty_subset _) hi
    (b:=12) (c:=1) (by
      intro S hs hd
      rw [empty_inter,card_empty]
      have := card_le_card (show (J \ Q) ∩ S ⊆ S from inter_subset_right)
      have := hu _ hs hd
      split
      next hm =>
        have hn : S.card ≠ 12 := fun he => h S hs hd he hm
        omega
      next => omega)
  rw [hn,card_empty] at hh
  push_cast at hh
  linarith only [hh,hx]

end QuadDozen

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
