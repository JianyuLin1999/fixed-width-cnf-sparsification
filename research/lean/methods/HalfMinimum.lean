import HalfIndependence
import HalfReverse
import TreeEquality

/-!
# A single surviving row always gives a cover
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

def passes (a : ℝ) (i : ℕ) := 1 - small a i

theorem passes_eq (m : ℕ) (a : ℝ) :
    trial m (passes a) = 1 - rare m a := by
  unfold trial passes rare
  rw [law_sub',law_const]
  rfl

omit [DecidableEq V] in
theorem singleton_budget {v : V} {w : V → ℝ} (hw : W.Nonempty) (hv : v ∈ W) :
    value w {W} ≤ w v := by
  have hb : Based ({W} : Graph V) W := by simpa [Based] using hw
  have hg : Covers {{v}} ({W} : Graph V) := by
    constructor
    · intro E he
      rw [mem_singleton.mp he]
      exact ⟨_,mem_singleton_self _,singleton_subset_iff.mpr hv⟩
    · intro E he
      rw [mem_singleton.mp he]
      exact ⟨singleton_nonempty _,W,mem_singleton_self _,singleton_subset_iff.mpr hv⟩
  simpa [price] using min_price hb w hg

omit [DecidableEq V] in
theorem one_min (W : Finset V) (v : V) (hv : v ∈ W) (f : V → ℕ) (a : ℝ) :
    ∃ u ∈ W, (f u:ℝ) ≤ a + max ((f v:ℝ)-a) 0 * ∏ i ∈ W, passes a (f i) := by
  by_cases h : ∃ u ∈ W, (f u:ℝ) ≤ a
  · obtain ⟨u,hu,hl⟩ := h
    have hz : (∏ i ∈ W, passes a (f i)) = 0 :=
      prod_eq_zero hu (by simp [passes,small,hl])
    exact ⟨u,hu,by simpa [hz] using hl⟩
  have hz : (∏ i ∈ W, passes a (f i)) = 1 := by
    apply prod_eq_one
    intro i hi
    have hh : ¬(f i:ℝ) ≤ a := fun he => h ⟨i,hi,he⟩
    simp [passes,small,hh]
  exact ⟨v,hv,by rw [hz,mul_one]; linarith [le_max_left ((f v:ℝ)-a) 0]⟩

theorem bound_row [Fintype V] {v : V} (hm : 0 < m) (hy : 0 ≤ y) (hw : W.Nonempty)
    (hv : v ∈ W) (ha : a ≤ (m:ℝ)/2) (Z : Finset (V × Fin m)) :
    τ y (induced (blow {W} m) Z) ≤
    y * (a + ((m:ℝ)/2-a) * (∏ u ∈ W, passes a (fibre Z u).card) +
         max ((fibre Z v).card - (m:ℝ)/2) 0) := by
  have hr : ranked ({W} : Graph V) W W.card :=
    fun E he => by rw [mem_singleton.mp he];exact ⟨hw,Subset.rfl,le_rfl⟩
  rw [compression hr hm hy]
  obtain ⟨u,hu,h⟩ := one_min W v hv (fun i => (fibre Z i).card) a
  refine (singleton_budget hw hu).trans (mul_le_mul_of_nonneg_left ?_ hy)
  let M := ∏ i ∈ W, passes a (fibre Z i).card
  have hn : 0 ≤ M := by apply prod_nonneg; intros; unfold passes small;split <;> norm_num
  have ht : M ≤ 1 := prod_le_one
    (by intros;unfold passes small;split <;> norm_num)
    (by intros;unfold passes small;split <;> norm_num)
  have hh : max ((fibre Z v).card - a) 0 ≤
      m/2-a + max ((fibre Z v).card - (m:ℝ)/2) 0 := by
    apply max_le <;> linarith [le_max_left ((fibre Z v).card - (m:ℝ)/2) 0,
      le_max_right ((fibre Z v).card - (m:ℝ)/2) 0]
  have hl := mul_le_mul_of_nonneg_right hh hn
  have h' := mul_le_mul_of_nonneg_left ht (le_max_right ((fibre Z v).card - (m:ℝ)/2) 0)
  unfold M at hl h'
  linarith

end
end Flagship.Containers.Routing.Half
