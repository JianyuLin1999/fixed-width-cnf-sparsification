import FiniteUpper

/-!
# A partition reusable at every auxiliary budget
-/
namespace Robust.Upper
open Finset Filter Scale Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {n k w p a : ℕ} {s x b δ C : ℝ}

theorem Tree.sparse (h : Tree k) (hk : 2 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ s : ℝ, 0 ≤ s → s ≤ c*n → Sparse k n s C := by
  obtain ⟨b,δ,hb,hd,ht⟩ := h
  refine ⟨min δ 1,max b (alphabet k),lt_min hd zero_lt_one,min_le_right _ _,
    hb.trans_le (le_max_left _ _),?_⟩
  intro n hn s hs hsn
  have hu : s ≤ n := hsn.trans (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
  by_cases he : level n s = n
  · exact whole hn hk hs (le_max_right _ _) he
  obtain ⟨hp,hx⟩ := uncapped hn hu he
  have hp' := zero_lt_one.trans hp
  have he' : s/n ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    exact hsn.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  intro F hw
  obtain ⟨m,G,hm,hg,hg',hc⟩ := ht (s/n) (by positivity) he' n hn F hw
  exact ⟨m,G,hm.trans (leaf_exponent hn hs),hg,hg',fun i =>
    (hc i).trans (leaf_size hn hp' hu hb (le_max_left _ _) hx k)⟩

def Compiles (k n : ℕ) (s C : ℝ) :=
  ∀ F : CNF (Fin n), Width F k →
    ∃ (m : ℕ) (G : Fin m → CNF (Fin n)), (m:ℝ) ≤ Real.exp s ∧ Partition F G ∧
      ∀ i a, ∃ p, Realizes (G i) k a p ∧
        (p:ℝ)*(depth n (level n s)+extra n k a) ≤ C*demand n k (level n s)

def overheadBound (k : ℕ) (C : ℝ) := constant k*(C+overhead k)

theorem Sparse.compiles (h : Sparse k n s C) (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ level n s) :
    Compiles k n s (overheadBound k C) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro F hw
  obtain ⟨m,G,hm,hg,hg',hc⟩ := h F hw
  refine ⟨m,G,hm,hg,fun i a => ?_⟩
  have hu := piece_size (C:=C) (hg' i) hk hx (by simpa using level_le n s)
    (by simpa using hc i) a
  simpa only [overheadBound,demand,Fintype.card_fin,mul_assoc] using hu

theorem overhead_pos (k : ℕ) (hc : 0 < C) : 0 < overheadBound k C := by
  unfold overheadBound constant overhead
  positivity

end
end Robust.Upper
