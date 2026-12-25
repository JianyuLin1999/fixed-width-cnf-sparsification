import JumpNext

/-!
# Inspecting a leaf of largest discount first
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
variable {C : I → Finset V} {v U A : ℝ}

theorem LocalData.final_one (h : LocalData w B C L m T v U A ε)
    (hR : R ⊆ L) (hn : (L \ R).card = 1) :
    funds w B C L R m (leftGain w B C L R m v U A) := by
  obtain ⟨i,he⟩ := card_eq_one.mp hn
  have hi : i ∈ L \ R := he.symm ▸ mem_singleton_self i
  have hi' := mem_sdiff.mp hi
  have hi'' : insert i R = L := by
    refine Subset.antisymm (insert_subset hi'.1 hR) fun j hj => ?_
    by_cases h : j ∈ R
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (Or.inl (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨hj,h⟩)))
  have hc : R.card = m := by
    rw [card_sdiff_of_subset hR,h.count] at hn
    omega
  have hh : funds w B C L (insert i R) m ((m:ℝ)*mass w (remain B C L)/2) :=
    by rw [hi'']; exact at_end h.pos h.light (Nat.cast_nonneg _)
  refine (extend h.pos h.light (by positivity) hR hi'.2 hh).weaken ?_
  unfold leftGain
  rw [he,sum_singleton,hc]
  have hs := gain_base (g:=mass w (remain B C L)) (Nat.cast_nonneg (α:=ℝ) m)
    h.low h.nonneg (h.cap i hi'.1) (saving_nonneg _ _)
  have hp : 0 ≤ discountRate w (outer B C) R :=
    (rate_bounds h.pos h.light hR (b:=A) (fun j hj => h.cap j (hR hj))).1
  have hx : 0 ≤ cut w B C i := saving_nonneg _ _
  have hm := mass_nn h.pos (remain B C (insert i R))
  exact hs.trans (le_add_of_nonneg_left (by positivity))

theorem LocalData.order (h : LocalData w B C L m T v U A ε)
    (hR : R ⊆ L) (hn : 0 < (L \ R).card) :
    funds w B C L R m (leftGain w B C L R m v U A) := by
  generalize he : (L \ R).card = k at hn
  induction k using Nat.strong_induction_on generalizing R with
  | h k ih =>
    by_cases hk : k = 1
    · exact h.final_one hR (he.trans hk)
    obtain ⟨i,hi,hm⟩ := exists_max_image (L \ R) (cut w B C) (card_pos.mp (he.symm ▸ hn))
    have hi' := mem_sdiff.mp hi
    have hs : L \ insert i R = (L \ R).erase i := by ext; simp; grind
    have hc : (L \ insert i R).card = k-1 := by rw [hs,card_erase_of_mem hi,he]
    have ht := ih (k-1) (by omega) (insert_subset hi'.1 hR) hc (by omega)
    exact (h.advance hR hi ht).weaken (le_add_of_nonneg_right (bonus_nonneg h.high hm))

theorem LocalData.full (h : LocalData w B C L m T v U A ε)
    (hm : 1 ≤ m) (hi : i₀ ∈ L) (ha : cut w B C i₀ = A)
    (hc : Costly H w T) (hb : Hits (singles B) H)
    (hh : ∀ i ∈ L, Hits (singles (C i)) H) (hr : ranked H W L.card) :
    gain m v U A (mass w (remain B C L)) 0 (∑ i ∈ L, cut w B C i) +
      (1-v)*(((m:ℝ)+1)*A - ∑ i ∈ L, cut w B C i)/2 ≤ m*v := by
  have hS : ({i₀} : Finset I) ⊆ L := singleton_subset_iff.mpr hi
  have h₁ := h.order hS (by rw [card_sdiff_of_subset hS,h.count,card_singleton]; omega)
  have h₂ := h.advance (empty_subset L) (show i₀ ∈ L \ ∅ by simpa using hi) h₁
  have h₃ := h₂.bound (by positivity) hc hb hh hr
  simpa only [leftGain,bonus,card_empty,Nat.cast_zero,sdiff_empty,h.count,Nat.cast_succ,
    ha,h.base,add_sub_cancel_left] using h₃

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
