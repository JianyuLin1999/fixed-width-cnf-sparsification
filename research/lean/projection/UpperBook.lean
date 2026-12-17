import ExactSizes

/-!
# One fixed dictionary for all signed inputs on the same variables
-/
namespace Robust.Upper
open Finset Filter Scale Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {n k w p a : ℕ} {s x b δ C : ℝ}

open Typical Typical.ProjectedDictionary

def dictConstant (k : ℕ) (C : ℝ) := 1+C*(fee k 1+k)

theorem dict_pos (k : ℕ) (hC : 0 < C) : 0 < dictConstant k C := by
  have hh := fee_ge zero_lt_one le_rfl k
  unfold dictConstant
  positivity

theorem count (hn : 0 < n) (hk : 1 ≤ k) (hx : 1 ≤ x)
    (hu : x ≤ n) (hp : (p:ℝ) ≤ C*cost n k x) :
    ((Typical.Budget.catalogue n 0 k p).card:ℝ) ≤ Real.exp (dictConstant k C*demand n k x) := by
  have h₀ := book_card (Fin n) 0 k p
  rw [Fintype.card_fin,Nat.zero_min,Nat.add_zero] at h₀
  have h₁ := tariff_identity hn hk le_rfl hx hu zero_lt_one 0
  rw [one_mul,Nat.zero_min,Nat.cast_zero,add_zero] at h₁
  have h₂ := (signed_bound hn k).trans h₁.ge
  have h₃ := tariff_ge hn hx hu zero_lt_one le_rfl k k 0
  refine (Nat.cast_le.mpr card_image_le).trans ((Nat.cast_le.mpr h₀).trans
    ((tilted (Real.one_le_exp h₃) h₂ p).trans ?_))
  rw [Real.log_exp,Real.exp_le_exp]
  have he := fixed_upper hk hx hu zero_lt_one le_rfl 0
  rw [show extra n k 0 = 0 by simp [extra],add_zero] at he
  have hb := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) p)
  have hd := depth_ge hx hu
  have hh := fee_ge zero_lt_one le_rfl k
  have hs := zero_lt_one.trans_le hd
  have hv := zero_lt_one.trans_le hx
  have hr := mul_le_mul_of_nonneg_right hp (show 0 ≤ (fee k 1 + k)*depth n x by positivity)
  have ht := le_mul_of_one_le_right (show 0 ≤ cost n k x by unfold cost; positivity) hd
  unfold dictConstant demand
  linarith only [hb,hr,ht]

def Library (k n : ℕ) (s C : ℝ) :=
  ∃ D : Dictionary n, (D.card:ℝ) ≤ Real.exp (C*demand n k (level n s)) ∧
    ∀ F : CNF (Fin n), Width F k →
      ∃ A ⊆ D, (A.card:ℝ) ≤ Real.exp s ∧ A.biUnion id = points {x | Sat F x}

theorem Sparse.library (h : Sparse k n s C) (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ level n s)
    (hc : 0 < C) : Library k n s (dictConstant k C) := by
  let p := ⌊C*cost n k (level n s)⌋₊
  have he := zero_lt_one.trans_le hx
  have hp : (p:ℝ) ≤ C*cost n k (level n s) := Nat.floor_le (by unfold cost; positivity)
  refine ⟨_,count hn (by omega : 1 ≤ k) hx (level_le _ _) hp,?_⟩
  intro F hw
  obtain ⟨m,G,hm,hg,hg',hs⟩ := h F hw
  let f := fun i => points {x | Sat (G i) x}
  refine ⟨univ.image f,?_,(Nat.cast_le.mpr (card_image_le.trans (by simp : (univ : Finset (Fin m)).card ≤ m))).trans hm,?_⟩
  · intro W hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact mem_image_of_mem _ ((unchanged (hg' i) 0).more le_rfl (Nat.le_floor (hs i))).mem
  ext x
  simp [f,hg.1]

end
end Robust.Upper
