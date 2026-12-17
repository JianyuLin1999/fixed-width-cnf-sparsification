import ExpandCost

/-!
# A small legal sample with a cheap remainder
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

omit [DecidableEq V] in
theorem by_mean (ha : 0 < a) (hu : H.Nonempty) (f : Finset V → ℝ)
    (hf : ∑ Y ∈ H, a^Y.card * f Y ≤ x * ∑ Y ∈ H, a^Y.card) :
    ∃ Y ∈ H, f Y ≤ x := by
  by_contra! h
  apply lt_irrefl (x * ∑ Y ∈ H, a^Y.card)
  refine lt_of_lt_of_le ?_ hf
  rw [mul_sum]
  refine sum_lt_sum_of_nonempty hu fun Y hy => ?_
  rw [mul_comm]
  exact mul_lt_mul_of_pos_left (h Y hy) (by positivity)

theorem drop_rank (hq : 0 < q) (ha : 256*q ≤ a)
    (hr : ranked H W k) (hg : Guards K P H) (hp : P ⊆ W) (hl : Legal K P)
    (hc : 0 ≤ c) (hc' : 4*c ≤ 1) (hn : Sparse K W b c q)
    (hb : b+c*(P.card+2*a*W.card) ≤ M/4)
    (hs : k ≤ 2*s) (hm : j*(k-s-1) ≤ k) (hh : M ≤ 2^j*k) :
    ∃ X ⊆ W, Legal K (P ∪ X) ∧ X.card ≤ 2*a*W.card ∧
      bill q (remain H (early K H W (P ∪ X) s) X) ≤ (1/2:ℝ)^k * M := by
  have ha' : 0 < a := by linarith
  let z := 2*a*W.card
  let L := window K W P z
  have hx : ∅ ∈ L := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      by simpa using hl⟩,?_⟩
    simp only [card_empty,Nat.cast_zero]
    unfold z;positivity
  have ht : (1:ℝ)*k ≤ 2^j*k :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  have hu : ∀ Y ∈ window K W P (z+k), 2*(q*(blocked K W (P ∪ Y)).card) ≤ 2^j*k := by
    intro Y hy
    obtain ⟨hY,hy'⟩ := mem_filter.mp hy
    have h₀ := local_bound hc hn hp hY
    have h₁ := mul_le_mul_of_nonneg_left hy' hc
    have h₂ := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α:=ℝ) k)
    unfold z at h₁
    linarith
  have av := average ha'.le hc hn hp
  have hb' : b+c*(P.card+a*W.card) ≤ M/4 := by
    linarith [mul_nonneg hc (show 0 ≤ a*W.card by positivity)]
  have hn' : 0 ≤ M := by
    have hz := hn P hp hl
    have h₀ : 0 ≤ q*(blocked K W P).card := by positivity
    linarith [mul_nonneg hc (show 0 ≤ a*W.card by positivity)]
  have hw : ∑ X ∈ L, a^X.card * bill q (remain H (early K H W (P ∪ X) s) X) ≤
      ((1/2:ℝ)^k * M) * ∑ X ∈ L, a^X.card := by
    refine (dispatch hq.le ha hs hr hg z).trans ?_
    calc
      _ ≤ ∑ Y ∈ window K W P (z+k), (1/2:ℝ)^k *
          (a^Y.card * (q*(blocked K W (P ∪ Y)).card)) :=
        sum_le_sum fun Y hy => estimate hq.le ha'.le hr hm (hu _ hy)
      _ ≤ ∑ Y ∈ pool K W P, (1/2:ℝ)^k * (a^Y.card * (q*(blocked K W (P ∪ Y)).card)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ (1/2:ℝ)^k * ((M/4)*(2 * ∑ X ∈ L, a^X.card)) := by
        rw [←mul_sum]
        refine mul_le_mul_of_nonneg_left (av.trans ?_) (by positivity)
        exact mul_le_mul hb' (enough ha' K W P)
          (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ _ := by
        have ht' := sum_nonneg (s:=L) (f:=fun X => a^X.card) fun _ _ => by positivity
        linarith [show 0 ≤ (1/2:ℝ)^k * M * (∑ X ∈ L, a^X.card) by positivity]
  obtain ⟨X,hX,hbX⟩ := by_mean ha' ⟨_,hx⟩ _ hw
  obtain ⟨hX,hsX⟩ := mem_filter.mp hX
  obtain ⟨hwX,hlX⟩ := mem_filter.mp hX
  exact ⟨X,mem_powerset.mp hwX,hlX,hsX,hbX⟩

end
end Flagship.Containers.Routing.Expansion
