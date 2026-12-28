import SeventeenCommon

/-!
# Counting labels carried by four-traces
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

theorem Failure.extension_limit (a : Failure W w f T J 4)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 5)
    (hu : ∀ R, RowAt f J R → R.card ≤ 7) (hq : RowAt f J Q) (he : Q.card = 7)
    (ha : A.card = 4) : ((J \ Q).filter fun k => through W f Q A k).card ≤ 3 := by
  let L := (J \ Q).filter fun k => through W f Q A k
  have witness (k) (hk : k ∈ L) :
      ∃ R, RowAt f J R ∧ Q ∩ R = A ∧ ¬ R ⊆ Q ∧ k ∈ R := by
    obtain ⟨hk,v,hv,hv',hn⟩ := mem_filter.mp hk
    obtain ⟨hk,hkn⟩ := mem_sdiff.mp hk
    have hr := (mem_filter.mp hv).2
    have hvk := mem_omissions.mpr (show k ∈ J ∧ v ∉ f k from ⟨hk,hn⟩)
    refine ⟨omissions f J v,⟨⟨filter_subset _ _,?_⟩,⟨k,hvk⟩,v,rfl⟩,
      (omissions_inside hq.sub.1 v).symm.trans hv',fun h => hkn (h hvk),hvk⟩
    obtain ⟨i,hi,hi'⟩ := hr.some_out
    exact fun hh => hi' (mem_omissions.mpr ⟨hi,(mem_omissions.mp (hh (hq.sub.1 hi))).2⟩)
  change L.card ≤ 3
  rcases L.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h]; simp
  obtain ⟨R,hr,hr',hn,_⟩ := witness k hk
  have hs : L ⊆ R \ Q := by
    intro j hj
    obtain ⟨S,hs,hs',ht,hj'⟩ := witness j hj
    have heq := a.unique_extension ho hz hq (show 3 ≤ A.card by omega)
      (show A ≠ Q by intro h; rw [h] at ha; omega) hs hr hs' hr' ht hn
    exact mem_sdiff.mpr ⟨heq ▸ hj',(mem_sdiff.mp (mem_filter.mp hj).1).2⟩
  refine (card_le_card hs).trans ?_
  rw [card_sdiff,hr',ha]
  have := hu R hr
  omega

theorem Failure.seven_bad (a : Failure W w f T J 4)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 5)
    (hu : ∀ R, RowAt f J R → R.card ≤ 7) (hq : RowAt f J Q) (he : Q.card = 7)
    (D : Finset (Finset I)) (hd : D.card = 3) (hf : ∀ A ∈ D, A ⊆ Q ∧ A.card = 4) :
    ((J \ Q).filter fun k => 2 ≤ (D.filter fun A => through W f Q A k).card).card ≤ 4 := by
  let L := (J \ Q).filter fun k => 2 ≤ (D.filter fun A => through W f Q A k).card
  have hh : L.card * 2 ≤ D.card * 3 := by
    calc
      _ = ∑ _k ∈ L, 2 := by simp
      _ ≤ ∑ k ∈ L, (D.filter fun A => through W f Q A k).card :=
        sum_le_sum fun _ hk => (mem_filter.mp hk).2
      _ = ∑ A ∈ D, (L.filter fun k => through W f Q A k).card := by
        have aux {α : Type v} (M : Finset α) (p : α → Prop) [DecidablePred p] :
            (M.filter p).card = ∑ i ∈ M, if p i then 1 else 0 := by
          rw [←sum_filter]; simp
        simp only [aux]
        rw [sum_comm]
      _ ≤ ∑ _A ∈ D, 3 := by
        refine sum_le_sum fun A ha => ?_
        exact (card_le_card (filter_subset_filter _ (show L ⊆ J \ Q from filter_subset _ _))).trans
          (a.extension_limit ho hz hu hq he (hf A ha).2)
      _ = _ := by simp
  change L.card ≤ 4
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
