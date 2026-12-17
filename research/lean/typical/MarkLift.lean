import StarCount

/-!
# Lifting correlation bounds by grouping a monomial and a mark by their union
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {d : ℝ}

def coeff (F : Finset (Point n)) (r : ℕ) (W Y : Point n) :=
  ∑ S ∈ short r W with S ∪ Y = W, diff (val F) S

theorem coeff_bound (F : Finset (Point n)) (r : ℕ) (X Y : Point n) :
    |coeff F r X Y| ≤ 4^X.card := by
  have h (S) (hs : S ∈ (short r X).filter fun S => S ∪ Y = X) :
      |diff (val F) S| ≤ 2^X.card :=
    (diff_bound _ _).trans (pow_le_pow_right₀ (by norm_num)
      (card_le_card (mem_short.mp (mem_filter.mp hs).1).1))
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum h).trans
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (show (short r X).filter (fun S => S ∪ Y = X) ⊆ X.powerset from
      (filter_subset _ _).trans (filter_subset _ _)) (fun _ _ _ => by positivity))
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

theorem short_group (hs : r+h ≤ t) (hx : X.card = i) (hy : Y ∈ short h X) :
    trunc F r X = ∑ W ∈ short (min (t+1) (i+1)) X,
      if Y ∈ short h W then coeff F r W Y else 0 := by
  have he (S) (hm : S ∈ short r X) :
      S ∪ Y ∈ short (min (t+1) (i+1)) X := by
    obtain ⟨hy,hh⟩ := mem_short.mp hy
    obtain ⟨hS,hr⟩ := mem_short.mp hm
    have h := union_subset hS hy
    have := card_le_card h
    have := card_union_le S Y
    exact mem_short.mpr ⟨h,by omega⟩
  rw [← sum_filter]
  let K := (short (min (t+1) (i+1)) X).filter fun W => Y ∈ short h W
  have hf (S) (hm : S ∈ short r X) : S ∪ Y ∈ K :=
    mem_filter.mpr ⟨he S hm,mem_short.mpr ⟨subset_union_right,(mem_short.mp hy).2⟩⟩
  change ∑ S ∈ short r X, diff (val F) S = _
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun W hw => ?_
  unfold coeff
  have hh := (mem_short.mp (mem_filter.mp hw).1).1
  congr 1
  ext S
  simp only [mem_filter,mem_short]
  constructor
  · rintro ⟨⟨_,h⟩,rfl⟩
    exact ⟨⟨subset_union_left,h⟩,rfl⟩
  exact fun h => ⟨⟨h.1.1.trans hh,h.1.2⟩,h.2⟩

theorem regroup (hs : r+h ≤ t) (hx : X.card = i) (v : Fin n) :
    trunc F r X * bias H F h X v =
    ∑ W ∈ short (min (t+1) (i+1)) X, test H F h (coeff F r) W v := by
  rw [bias_eq,mul_sum]
  have he (Y) (hy : Y ∈ short h X) :
      trunc F r X * mark H F Y v = ∑ W ∈ short (min (t+1) (i+1)) X,
        if Y ∈ short h W then coeff F r W Y * mark H F Y v else 0 := by
    rw [short_group hs hx hy,sum_mul]
    simp only [ite_mul,zero_mul]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun W hw => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (short_mono (mem_short.mp hw).1)]
  rfl

theorem polynomial (ha : Uniform A j) (hi : i < j) (hd : 0 ≤ d)
    (hm : Mixed H A h t d) (ht : r+h ≤ t) (F : Finset (Point n)) :
    |tip A i (fun X v => trunc F r X*bias H F h X v)| ≤ bill j t * d := by
  let g := test H F h (coeff F r)
  have hb : tip A i (fun X v => trunc F r X*bias H F h X v) =
      ∑ s ∈ range (min (t+1) (i+1)), tip A i (fun X v => ∑ W ∈ X.powersetCard s, g W v) := by
    rw [← tip_sum]
    refine tip_congr ha hi fun X hx v _ => ?_
    rw [regroup ht hx,short_sum]
  rw [hb]
  apply (abs_sum_le_sum_abs _ _).trans
  apply bill_pay (fun s hs => by have := mem_range.mp hs; omega) hd
  intro s hs
  have h' := mem_range.mp hs
  have he : |tip A s g| ≤ 4^s*d := hm s (by omega) F _ _ (by positivity)
    (fun X hx Y _ => (coeff_bound F r X Y).trans_eq (by rw [hx]))
  rw [smaller g ha hi (by omega),abs_mul,Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.choose_le_choose _ hi.le)) he
    (abs_nonneg _) (Nat.cast_nonneg _)

end
end Typical.Survival
