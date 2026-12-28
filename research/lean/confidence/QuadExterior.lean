import QuadDensity

/-!
# External coverage for every row of at least nine labels
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K D E : Finset (Finset I)} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

namespace Failure

variable (a : Failure W w f T J 5)
include a

theorem nine_pool (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 6)
    (hq : RowAt f J Q) (he : 9 ≤ Q.card) : extra W w f J Q < 2 := by
  have hh : 4 ≤ left W w f T Q := by
    by_contra! ht
    have := (a.fam.count_restriction hw hr hc ho Q).trans
      (at_most_eight (a.fam.remaining hq.ne) ht)
    omega
  linarith only [hz,hh,left_drop (T:=T) (W:=W) (w:=w) hq (le_refl _)]

theorem nine_opposite (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hq : RowAt f J Q) (he : 9 ≤ Q.card) :
    ∃ P, RowAt f J P ∧ Disjoint Q P ∧ 9 ≤ P.card := by
  by_contra! h
  have hx := a.nine_pool hw hr hc ho hz hq he
  have h₁ : 2 * Q.card < J.card := by exact_mod_cast a.row_half hq
  have h₂ : (Q.card:ℝ) ≤ 16 := by exact_mod_cast (show Q.card ≤ 16 by omega)
  have ht := a.fam.cover hq (b:=8) (fun P hp hd =>
    by exact_mod_cast Nat.le_of_lt_succ (h P hp hd))
  rw [hn] at ht
  push_cast at ht
  linarith only [ht,h₂,hx]

theorem nine_through (hn : J.card = 33)
    (hq : RowAt f J Q) (he : 9 ≤ Q.card) (hp : RowAt f J P) (hd : Disjoint Q P)
    (hx : extra W w f J P < 2) (hk : k ∈ J \ (Q ∪ P)) (hi : i ∈ Q) :
    ∃ R, RowAt f Q R ∧ i ∈ R ∧ through W f Q R k := by
  obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
  have hki : k ∉ P := fun h => hk' (mem_union_right _ h)
  have hkq : k ∉ Q := fun h => hk' (mem_union_left _ h)
  let D := pool W f J P
  have h₁ : 1 ≤ mass w (D \ f i) := by
    unfold D
    rw [pool_charge (hq.sub.1 hi)]
    exact a.fam.charge hp (hq.sub.1 hi) (fun h => disjoint_left.mp hd hi h)
  have h₂ : 1 ≤ mass w (D \ f k) := by
    unfold D
    rw [pool_charge hk]
    exact a.fam.charge hp hk hki
  have h₃ := a.fam.mono (show (D \ f i) ∩ (D \ f k) ⊆ (living W f Q \ f k) \ f i from by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    obtain ⟨hD,hi'⟩ := mem_sdiff.mp hv
    have hh := (mem_sdiff.mp hv').2
    have hr := (hp.neighbor hD).1
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hD).1).1,
      ⟨⟨filter_subset _ _,?_⟩,⟨i,mem_omissions.mpr ⟨hi,hi'⟩⟩,v,rfl⟩⟩,hh⟩,hi'⟩
    intro hs
    have hne : Q ≠ omissions f J v := fun e => hkq (e.symm ▸ mem_omissions.mpr ⟨hk,hh⟩)
    have hm := QuadDozen.eighthalf a hn hq hr hne
    rw [← omissions_inside hq.sub.1] at hm
    have := card_le_card hs
    omega)
  have h₄ : mass w ((D \ f i) ∪ (D \ f k)) ≤ extra W w f J P :=
    a.fam.mono (show (D \ f i) ∪ (D \ f k) ⊆ D from union_subset sdiff_subset sdiff_subset)
  have hb : 0 < mass w ((living W f Q \ f k) \ f i) := by
    change _ ≤ mass w D at h₄
    change mass w D < 2 at hx
    unfold mass at hx h₁ h₂ h₃ h₄ ⊢
    linarith only [hx,h₁,h₂,h₃,h₄,(show (∑ v ∈ (D \ f i) ∪ (D \ f k), w v) + (∑ v ∈ (D \ f i) ∩ (D \ f k), w v) =
    (∑ v ∈ D \ f i, w v) + (∑ v ∈ D \ f k, w v) from sum_union_inter)]
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr
    (show ((living W f Q \ f k) \ f i) ≠ ∅ from by
      intro h
      rw [h,mass,sum_empty] at hb
      exact (lt_irrefl _ hb))
  obtain ⟨hv,hi'⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hk'⟩ := mem_sdiff.mp hv
  exact ⟨_,(mem_filter.mp hv).2,mem_omissions.mpr ⟨hi,hi'⟩,v,hv,rfl,hk'⟩

end Failure

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
