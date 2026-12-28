import SeventeenSupport

/-!
# Balanced traces on eight separated labels below price 7/2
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

/-- The consequences of separation and the two-unit price drop on three labels. -/
structure Octet (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ) (Q : Finset I) : Prop where
  fam : Family W w f T
  size : Q.card = 8
  low : left W w f T Q < 7/2
  small : ∀ R, RowAt f Q R → R.card ≤ 4
  three : ∀ R ⊆ Q, 3 ≤ R.card → 2 < left W w f T R
  sep : Separated w f Q

theorem Failure.octet (a : Failure W w f T J 4)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hq : RowAt f J Q) (he : Q.card = 8) (hz : left W w f T Q < 7/2) :
    Octet W w f T Q := by
  refine ⟨a.fam,he,hz,?_,fun R hs h => a.fam.three_strict ho
    (a.separated.sub (hs.trans hq.sub.1)) h,a.separated.sub hq.sub.1⟩
  intro R hR
  have ht : left W w f T R < 3 := by linarith only [a.fam.price_drop hR,hz]
  have h := a.fam.four_count hw hr hc ho hR.ne (by linarith only [ht])
  have hf : ⌊left W w f T R⌋₊ < 3 :=
    (Nat.floor_lt (a.fam.remaining hR.ne)).mpr (by push_cast; exact ht)
  exact h.trans (Nat.pow_le_pow_right (n:=2) (by decide)
    (show ⌊left W w f T R⌋₊ ≤ 2 by omega))

theorem Octet.cheap (a : Octet W w f T Q)
    (hp : RowAt f Q P) (hb : 3 ≤ P.card) : extra W w f Q P < 3/2 := by
  linarith only [a.low,a.three P hp.sub.1 hb,left_drop (T:=T) (w:=w) (W:=W) hp (le_refl _)]

theorem Octet.two_inter (a : Octet W w f T Q)
    (hp : RowAt f Q P) (he : P.card = 4)
    (hr : RowAt f Q R₀) (hn : P ≠ R₀) : (P ∩ R₀).card ≤ 2 := by
  by_contra! hh
  have hs : RowAt f P (P ∩ R₀) := by
    obtain ⟨v,hv⟩ := hr.witness
    refine ⟨⟨inter_subset_left,fun ht => hn (eq_of_subset_of_card_le
      (ht.trans inter_subset_right) ((a.small _ hr).trans_eq he.symm))⟩,
      card_pos.mp (by omega),v,?_⟩
    rw [omissions_inside hp.sub.1,hv]
  have h := a.three _ (hs.sub.1.trans hp.sub.1) hh
  linarith only [h,a.low,a.fam.price_drop hs,a.fam.price_drop hp]

theorem Octet.no_three (a : Octet W w f T Q)
    (hp : RowAt f Q P) : P.card ≠ 3 := by
  intro he
  have hb := a.cheap hp he.ge
  have hx : ∃ B, RowAt f Q B ∧ Disjoint P B ∧ B.card = 4 := by
    by_contra! hn
    have hh := a.fam.cover hp (b:=3) (by
      intro B hr hd
      have := hn B hr hd
      have := a.small B hr
      exact_mod_cast (show B.card ≤ 3 by omega))
    rw [he,a.size] at hh
    norm_num at hh
    linarith only [hh,hb]
  obtain ⟨B,hr,hd,hc⟩ := hx
  obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬ Q ⊆ P ∪ B from by
    intro hs
    have := (card_le_card hs).trans (card_union_le P B)
    have := a.size
    omega)
  have hi' : i ∈ Q \ P := mem_sdiff.mpr ⟨hi,fun h => hn (mem_union_left _ h)⟩
  have hh := a.fam.row_test_pair hp hr.sub.1 hd hi' hi' (k:=4) (by
    intro S hs _
    by_cases ht : B = S
    · subst S
      have hiB : i ∉ B := fun h => hn (mem_union_right _ h)
      rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hiB),inter_self,hc]
      simp
    have := a.two_inter hr hc hs ht
    have hu : ({i} ∩ S).card ≤ 1 := (card_le_card inter_subset_left).trans_eq (card_singleton i)
    omega)
  rw [hc] at hh
  push_cast at hh
  linarith only [hh,hb]

theorem Octet.other_half (a : Octet W w f T Q)
    (hp : RowAt f Q P) (he : P.card = 4) : RowAt f Q (Q \ P) := by
  by_contra hn
  have hh := a.fam.cover hp (b:=2) fun R hr hd => by
    have hs : R ⊆ Q \ P := fun i hi => mem_sdiff.mpr
      ⟨hr.sub.1 hi,fun h => disjoint_left.mp hd h hi⟩
    have hl := card_lt_card (show R ⊂ Q \ P from
      ⟨hs,fun h => hn ((Subset.antisymm hs h) ▸ hr)⟩)
    rw [card_sdiff_of_subset hp.sub.1,a.size,he] at hl
    have := a.no_three hr
    exact_mod_cast (show R.card ≤ 2 by omega)
  rw [he,a.size] at hh
  norm_num at hh
  linarith only [hh,a.cheap hp (by omega)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
