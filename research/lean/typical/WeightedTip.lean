import LongMarks

/-!
# Testing any low degree polynomial against a weighted centered mark
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}
variable {w : Point n → ℝ}


def expansion (φ : Point n → ℝ) (r : ℕ) (X : Point n) := ∑ Y ∈ short r X, φ Y
def fused (φ : Point n → ℝ) (r : ℕ) (W Y : Point n) :=
  ∑ S ∈ short r W with S ∪ Y = W, φ S

theorem fused_bound (hK : 0 ≤ K) (hp : ∀ S, S.card < r → |φ S| ≤ K) (X Y : Point n) :
    |fused φ r X Y| ≤ 4^X.card*K := by
  have h (S) (hs : S ∈ (short r X).filter fun S => S ∪ Y = X) :
      |φ S| ≤ K := hp S (mem_short.mp (mem_filter.mp hs).1).2
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum h).trans
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (show (short r X).filter (fun S => S ∪ Y = X) ⊆ X.powerset from
      (filter_subset _ _).trans (filter_subset _ _)) (fun _ _ _ => hK))
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hK

theorem fuse_by_union (hs : r+h ≤ t) (hx : X.card = i) (hy : Y ∈ short h X) :
    expansion φ r X = ∑ W ∈ short (min (t+1) (i+1)) X,
      if Y ∈ short h W then fused φ r W Y else 0 := by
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
  change ∑ S ∈ short r X, φ S = _
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun W hw => ?_
  unfold fused
  have hh := (mem_short.mp (mem_filter.mp hw).1).1
  congr 1
  ext S
  simp only [mem_filter,mem_short]
  constructor
  · rintro ⟨⟨_,h⟩,rfl⟩
    exact ⟨⟨subset_union_left,h⟩,rfl⟩
  exact fun h => ⟨⟨h.1.1.trans hh,h.1.2⟩,h.2⟩


theorem fuse_test (hs : r+h ≤ t) (hx : X.card = i) (v : Fin n) :
    expansion φ r X * test H G h (fun _ Y => w Y) X v =
    ∑ W ∈ short (min (t+1) (i+1)) X, test H G h (fun U Y => fused φ r U Y * w Y) W v := by
  rw [test,mul_sum]
  have he (Y) (hy : Y ∈ short h X) :
      expansion φ r X * (w Y * mark H G Y v) = ∑ W ∈ short (min (t+1) (i+1)) X,
        if Y ∈ short h W then fused φ r W Y * w Y * mark H G Y v else 0 := by
    rw [fuse_by_union hs hx hy,sum_mul]
    simp only [ite_mul,zero_mul,mul_assoc]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun W hw => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (short_mono (mem_short.mp hw).1)]
  rfl

theorem test_weighted (ha : Uniform A j) (hi : i < j) (hd : 0 ≤ d)
    (hm : Mixed H A h t d) (ht : r+h ≤ t) (hK : 0 ≤ K)
    (hp : ∀ S, S.card < r → |φ S| ≤ K) (hw : ∀ Y, |w Y| ≤ 1)
    (G : Finset (Point n)) :
    |tip A i (fun X v => expansion φ r X*test H G h (fun _ Y => w Y) X v)| ≤
      bill j t * (K*d) := by
  let g := test H G h (fun U Y => fused φ r U Y * w Y)
  have hb : tip A i (fun X v => expansion φ r X*test H G h (fun _ Y => w Y) X v) =
      ∑ s ∈ range (min (t+1) (i+1)), tip A i (fun X v => ∑ W ∈ X.powersetCard s, g W v) := by
    rw [← tip_sum]
    refine tip_congr ha hi fun X hx v _ => ?_
    rw [fuse_test ht hx,short_sum]
  rw [hb]
  apply (abs_sum_le_sum_abs _ _).trans
  apply bill_pay (fun s hs => by have := mem_range.mp hs; omega) (mul_nonneg hK hd)
  intro s hs
  have h' := mem_range.mp hs
  have he : |tip A s g| ≤ 4^s*(K*d) := by
    rw [←mul_assoc]
    apply hm s (by omega) G _ _ (by positivity)
    intro X hx Y _
    rw [abs_mul,←hx]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw Y)).trans (fused_bound hK hp X Y)
  rw [smaller g ha hi (by omega),abs_mul,Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.choose_le_choose _ hi.le)) he
    (abs_nonneg _) (Nat.cast_nonneg _)

end
end Typical.Survival
