import AllBudgets

/-!
# Every signed width-k input has a compressed exact representation
-/
namespace Flagship.Grouping
open Finset Projected
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {F : CNF X} {n k : ℕ}

theorem signed_card (hw : Width F k) :
    F.card ≤ B (Fintype.card X*2) k := by
  have hs : F ⊆ small (univ : Finset (Lit X)) k :=
    fun C hc => mem_small.mpr ⟨subset_univ _,hw _ hc⟩
  simpa [card_small,Lit] using card_le_card hs

def alphabet (k : ℕ) : ℝ := ((k:ℝ)+1)*2^k

theorem signed_bound (hn : 0 < n) (k : ℕ) :
    (B (n*2) k:ℝ) ≤ alphabet k * (n:ℝ)^k := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Typical.Coding.alphabet (n*2) k (by omega))
  push_cast at h
  rw [mul_pow] at h
  unfold alphabet
  linarith only [h]

theorem depth_self (hn : 0 < n) : depth n n = 1 := by
  rw [depth,div_self (by positivity),Real.log_one,add_zero]

theorem cost_self (n : ℕ) (hk : 1 ≤ k) : cost n k n = (n:ℝ)^k := by
  rw [cost,← pow_succ',Nat.sub_add_cancel hk]

def denseConstant (k : ℕ) := constant k * (alphabet k + overhead k)

theorem dense [Nonempty X] (hw : Width F k) (hk : 2 ≤ k) (a : ℕ) :
    ∃ m, Realizes F k a m ∧
      (m:ℝ)*(1+extra (Fintype.card X) k a) ≤ denseConstant k * (Fintype.card X:ℝ)^k := by
  have hn : 0 < Fintype.card X := Fintype.card_pos
  have hf : (F.card:ℝ) ≤ alphabet k * cost (Fintype.card X) k (Fintype.card X) := by
    rw [cost_self _ (by omega)]
    exact (Nat.cast_le.mpr (signed_card hw)).trans (signed_bound hn k)
  obtain ⟨m,hm,hb⟩ := piece_size hw hk (by exact_mod_cast hn) le_rfl hf a
  rw [depth_self hn,cost_self _ (by omega),mul_one] at hb
  exact ⟨m,hm,hb⟩

end
end Flagship.Grouping
