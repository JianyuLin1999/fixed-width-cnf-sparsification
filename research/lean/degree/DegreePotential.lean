import DegreeRoute

/-!
# A vertex term and a single payment for each lost edge
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Decision
variable {V : Type*} [DecidableEq V] {H G L : Graph V} {W B X S E T C A : Finset V}
variable {P : Finset V → Prop} {q a b δ K D : ℝ} {m : ℕ}

variable {w : Finset V → ℝ}

def fund (K : ℝ) (G : Graph V) (w : Finset V → ℝ) (C : Finset V) : ℝ :=
  K*C.card + ∑ E ∈ induced G C, w E

theorem induced_sub (G : Graph V) (hs : A ⊆ C) : induced G A ⊆ induced G C :=
  fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans hs⟩

theorem change (hs : A ⊆ C) (K : ℝ) (G : Graph V) (w : Finset V → ℝ) :
    fund K G w C - fund K G w A =
      K * ((C.card:ℝ)-A.card) + ∑ E ∈ induced G C \ induced G A, w E := by
  have ht := sum_sdiff (induced_sub G hs) (f:=w)
  unfold fund
  linarith

theorem pay_edges (hs : A ⊆ C) (h : L ⊆ G) (hn : ∀ E ∈ G, 0 ≤ w E)
    (hw : ∀ E ∈ L, D ≤ w E) :
    D * (((induced L C).card:ℝ) - (induced L A).card) ≤
      ∑ E ∈ induced G C \ induced G A, w E := by
  have hu : induced L C \ induced L A ⊆ induced G C \ induced G A := by
    intro E he
    obtain ⟨hc,ha⟩ := mem_sdiff.mp he
    obtain ⟨he,ht⟩ := mem_filter.mp hc
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h he,ht⟩,fun hx =>
      ha (mem_filter.mpr ⟨he,(mem_filter.mp hx).2⟩)⟩
  calc
    _ = ∑ _E ∈ induced L C \ induced L A, D := by
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (induced_sub L hs),
        Nat.cast_sub (card_le_card (induced_sub L hs)),mul_comm]
    _ ≤ ∑ E ∈ induced L C \ induced L A, w E :=
      sum_le_sum fun E he => hw E (mem_filter.mp (mem_sdiff.mp he).1).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hu fun E he _ =>
      hn E (mem_filter.mp (mem_sdiff.mp he).1).1

theorem fund_pays (hK : 0 ≤ K) (h : largeAt H ∅ m ⊆ G)
    (hn : ∀ E ∈ G, 0 ≤ w E)
    (hk : 12*m*q/δ ≤ K) (hw : ∀ E ∈ largeAt H ∅ m, 4*q^m/δ ≤ w E) (W : Finset V) :
    Accounts H W m q δ (fund K G w) := by
  intro C _ A hs
  rw [change hs]
  have hx : 0 ≤ (C.card:ℝ)-A.card := sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hs))
  exact ⟨(mul_le_mul_of_nonneg_right hk hx).trans (le_add_of_nonneg_right (sum_nonneg
    fun E he => hn E (mem_filter.mp (mem_sdiff.mp he).1).1)),
    (pay_edges hs h hn hw).trans (le_add_of_nonneg_left (mul_nonneg hK hx))⟩

end
end Flagship.Containers.Routing.Degree
