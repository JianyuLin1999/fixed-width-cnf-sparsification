import SeventeenExtensionCount

/-!
# A unique large neighbor on ten labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

theorem Family.marker_repeat (a : Family W w f T)
    (hq : RowAt f J Q) (hi : i ∈ J \ Q) (n m : ℕ)
    (hk : ∀ R, RowAt f J R → Disjoint Q R →
      R.card + n * ({i} ∩ R).card ≤ m) :
    ((J \ Q).card:ℝ) + n ≤ extra W w f J Q * m := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hh := a.count hq (singleton_subset_iff.mpr hi) (disjoint_singleton_right.mpr hn)
  rw [card_singleton,Nat.cast_one] at hh
  have hd : Disjoint Q (J \ Q) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  refine (add_le_add (a.count hq sdiff_subset hd) (show (n:ℝ) ≤ _ from
    (mul_one (n:ℝ)).symm.le.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)))).trans ?_
  change _ ≤ mass w (pool W f J Q) * m
  rw [mass,sum_mul,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  rw [mul_left_comm (n:ℝ),←mul_add]
  obtain ⟨hr,he⟩ := hq.neighbor hv
  refine mul_le_mul_of_nonneg_left ?_ (a.pos v)
  have hs : ((J \ Q) ∩ omissions f J v).card ≤ (omissions f J v).card :=
    card_le_card inter_subset_right
  exact_mod_cast (Nat.add_le_add_right hs _).trans (hk _ hr he)

theorem Failure.seven_opposite (a : Failure W w f T J 4)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 17) (hz : left W w f T J < 5)
    (hu : ∀ R, RowAt f J R → R.card ≤ 7) (hq : RowAt f J Q) (he : Q.card = 7)
    (D : Finset (Finset I)) (hd : D.card = 3) (hf : ∀ A ∈ D, A ⊆ Q ∧ A.card = 4)
    (hk : ∀ P, RowAt f J P → Disjoint Q P → 5 ≤ P.card →
      ∀ k ∈ J \ (Q ∪ P), 2 ≤ (D.filter fun A => through W f Q A k).card) :
    13/7 ≤ extra W w f J Q ∧ ∃ P, RowAt f J P ∧ Disjoint Q P ∧ P.card = 7 ∧
      ∀ R, RowAt f J R → Disjoint Q R → 5 ≤ R.card → R = P := by
  let L := (J \ Q).filter fun k => 2 ≤ (D.filter fun A => through W f Q A k).card
  have hL : L.card ≤ 4 := a.seven_bad ho hz hu hq he D hd hf
  have hc : (J \ Q).card = 10 := by rw [card_sdiff_of_subset hq.sub.1,he,hn]
  have hs : 6 ≤ ((J \ Q) \ L).card := by
    rw [card_sdiff_of_subset (show L ⊆ J \ Q from filter_subset _ _)]
    omega
  have sub (P) (hp : RowAt f J P) (h : Disjoint Q P) (hb : 5 ≤ P.card) :
      (J \ Q) \ L ⊆ P := by
    intro k hm
    obtain ⟨hm,hn'⟩ := mem_sdiff.mp hm
    by_contra hh
    exact hn' (mem_filter.mpr ⟨hm,hk _ hp h hb k (mem_sdiff.mpr ⟨(mem_sdiff.mp hm).1,
      fun ht => hh ((mem_union.mp ht).resolve_left (mem_sdiff.mp hm).2)⟩)⟩)
  have hx : extra W w f J Q < 2 := by
    have h₁ := a.fam.six_separated ho (a.separated.sub hq.sub.1) (by omega)
    linarith only [h₁,hz,left_drop (T:=T) (W:=W) (w:=w) hq (le_refl _)]
  have hh : ∃ P, RowAt f J P ∧ Disjoint Q P ∧ 5 ≤ P.card := by
    by_contra! h
    have h₁ := a.fam.cover hq (b:=4) fun R hr hd => by
      exact_mod_cast Nat.le_of_lt_succ (h R hr hd)
    rw [hn,he] at h₁
    push_cast at h₁
    linarith only [hx,h₁]
  obtain ⟨P,hp,hqp,hb⟩ := hh
  have uniq (R) (hr : RowAt f J R) (hd : Disjoint Q R) (ha : 5 ≤ R.card) : R = P := by
    by_contra hne
    have hm := hs.trans (card_le_card (subset_inter (sub _ hr hd ha) (sub _ hp hqp hb)))
    have hg := a.four_inter hn hr hp hne
    omega
  obtain ⟨i,hi,hqi,hpi⟩ := a.outside_two hq hp
  have test (n : ℕ) (hn : P.card ≤ 4+n) :
      (10:ℝ) + n ≤ extra W w f J Q * (4+n) := by
    have hu := a.fam.marker_repeat hq (mem_sdiff.mpr ⟨hi,hqi⟩) n (4+n) (by
      intro R hr hd
      by_cases ht : 5 ≤ R.card
      · rw [uniq R hr hd ht,disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hpi),
          card_empty,mul_zero,add_zero]
        exact hn
      have hb : ({i} ∩ R).card ≤ 1 := (card_le_card inter_subset_left).trans_eq (card_singleton i)
      have := Nat.mul_le_mul_left n hb
      omega)
    rw [hc] at hu
    push_cast at hu
    exact hu
  have he' : P.card = 7 := by
    have hm := hu P hp
    by_contra hne
    have ht := test 2 (by omega)
    norm_num at ht
    linarith only [ht,hx]
  refine ⟨?_,P,hp,hqp,he',uniq⟩
  have ht := test 3 (by omega)
  norm_num at ht
  linarith only [ht]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
