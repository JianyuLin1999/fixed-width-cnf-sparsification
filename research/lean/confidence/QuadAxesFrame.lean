import ThirtyThreeSpectrum

/-!
# A sixteen-point restriction and its complementary eight-traces
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

variable {A B C X Y : Finset I}

structure QuadLow (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ) (Q : Finset I) : Prop where
  fam : Family W w f T
  size : Q.card = 16
  low : left W w f T Q < 9/2
  small : ∀ R, RowAt f Q R → R.card ≤ 4 ∨ R.card = 8
  three : ∀ R ⊆ Q, 3 ≤ R.card → 2 < left W w f T R
  sep : Separated w f Q
  inside : ∀ i, f i ⊆ W

theorem QuadLow.exists_eight (a : QuadLow W w f T Q) :
    ∃ A, RowAt f Q A ∧ A.card = 8 := by
  by_contra! hn
  have hs (R) (hr : RowAt f Q R) : R.card ≤ 4 := (a.small R hr).resolve_right (hn R hr)
  have hu (R) (hr : RowAt f Q R) : R.card ≤ 1 := by
    have h₁ := a.fam.cover hr (b:=4) (fun S hS _ => by exact_mod_cast hs S hS)
    rw [a.size] at h₁
    push_cast at h₁
    have h₂ := left_drop (W:=W) (w:=w) (T:=T) hr (le_refl _)
    have h₃ : (R.card:ℝ) ≤ 4 := by exact_mod_cast hs R hr
    have h₄ : R.card ≤ 2 := by
      by_contra! ht
      linarith only [h₁,h₂,h₃,a.low,a.three R hr.sub.1 ht]
    have h₅ : (R.card:ℝ) ≤ 2 := by exact_mod_cast h₄
    exact a.fam.cut_base (a.sep.sub hr.sub.1) (by linarith only [h₁,h₂,h₅,a.low])
  obtain ⟨R,hr⟩ := a.fam.exists_row (show 1 < Q.card by rw [a.size];decide)
  have h₁ := a.fam.cover hr (b:=1) (fun S hS _ => by exact_mod_cast hu S hS)
  rw [a.size] at h₁
  push_cast at h₁
  have h₂ : (R.card:ℝ) ≤ 1 := by exact_mod_cast hu R hr
  linarith only [h₁,h₂,a.low,a.fam.remaining hr.ne,
    left_drop (W:=W) (w:=w) (T:=T) hr (le_refl _)]

theorem QuadLow.cheap (a : QuadLow W w f T Q) (ha : RowAt f Q A) (he : A.card = 8) :
    extra W w f Q A < 3/2 := by
  have h : 3 ≤ left W w f T A := by
    by_contra! hh
    have := a.fam.four_below_three hh
    omega
  linarith only [a.low,h,left_drop (W:=W) (T:=T) (w:=w) ha (le_refl _)]

theorem QuadLow.oct (a : QuadLow W w f T Q) (ha : RowAt f Q A) (he : A.card = 8) :
    Octet W w f T A := by
  refine ⟨a.fam,he,by linarith only [a.fam.price_drop ha,a.low],?_,
    fun R hr => a.three R (hr.trans ha.sub.1),a.sep.sub ha.sub.1⟩
  intro R hr
  exact a.fam.four_below_three (by linarith only [a.low,a.fam.price_drop ha,a.fam.price_drop hr])

theorem QuadLow.opp (a : QuadLow W w f T Q) (ha : RowAt f Q A) (he : A.card = 8) :
    RowAt f Q (Q \ A) ∧ (Q \ A).card = 8 := by
  have hc : (Q \ A).card = 8 := by rw [card_sdiff_of_subset ha.sub.1,a.size,he]
  refine ⟨?_,hc⟩
  by_contra hn
  have h := a.fam.cover ha (b:=4) fun R hr hd => by
    have hs : R ⊆ Q \ A := fun _ h => mem_sdiff.mpr
      ⟨hr.sub.1 h,fun hh => disjoint_left.mp hd hh h⟩
    have hh := card_lt_card (show R ⊂ Q \ A from ⟨hs,
      fun t => hn ((Subset.antisymm hs t) ▸ hr)⟩)
    exact_mod_cast (a.small R hr).resolve_right (by omega)
  rw [a.size,he] at h
  norm_num at h
  linarith only [h,a.cheap ha he]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
