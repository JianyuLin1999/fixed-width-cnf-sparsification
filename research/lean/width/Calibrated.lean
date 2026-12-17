import LibrarySizes

/-!
# Finite compression at a specified pattern length
-/
namespace Flagship.Grouping
open Projected
noncomputable section
variable {p n k a : ℕ} {x : ℝ}

def bill (n m k : ℕ) (x : ℝ) := (m:ℝ)+overhead k*cost n k x

theorem base_bill (hk : 2 ≤ k) (hx : 1 ≤ x) (n : ℕ) :
    (n:ℝ)*x ≤ cost n k x := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ k-1 by omega)

theorem bill_ge (hx : 1 ≤ x) (m n k : ℕ) : (m:ℝ) ≤ bill n m k x := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  unfold bill overhead cost
  exact le_add_of_nonneg_right (by positivity)

def rate (n k p : ℕ) (x : ℝ) := Real.exp ((2+Real.log (ratio n k x))*p)

theorem calibrated (hk : 2 ≤ k) (hn : 0 < n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hp : 0 < p) (hr : rate n k p x ≤ x)
    (ha : 3*(n:ℝ)*rate n k p x ≤ a) (m : ℕ) :
    ∃ u : ℕ, 0 < u ∧ helpers n u p ≤ a ∧
      (p:ℝ)*amount n m k u p ≤ bill n m k x := by
  have hg := ratio_ge hx hxn k
  have hg' : 0 < ratio n k x := zero_lt_one.trans_le hg
  have ht := definitions_bound hg hp (hr.trans hxn)
  have hs := usage (show 1 ≤ k by omega) hn hx hxn (round_groups hg hp (hr.trans hxn)) m
  let u := ⌈ratio n k x*p⌉₊
  refine ⟨u,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · exact Nat.cast_le (α:=ℝ) |>.mp
      ((le_mul_of_one_le_left (by positivity : (0:ℝ) ≤ helpers n u p)
        (by exact_mod_cast hp : (1:ℝ) ≤ p)).trans (ht.trans ha))
  have h₁ : (p:ℝ)*helpers n u p ≤ 3*cost n k x := by
    refine ht.trans ((mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 3*n)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (base_bill hk hx n) (by norm_num)
  change (p:ℝ)*uses n m k u p ≤ _ at hs
  rw [amount,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,bill,overhead]
  linarith only [h₁,hs]

theorem compress_at {X : Type} [Fintype X] [Nonempty X] {F : CNF X} (hw : Width F k)
    (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ Fintype.card X)
    (hp : 0 < p) (hr : rate (Fintype.card X) k p x ≤ x)
    (ha : 3*(Fintype.card X:ℝ)*rate (Fintype.card X) k p x ≤ a) :
    ∃ m, Realizes F k a m ∧ (p:ℝ)*m ≤ bill (Fintype.card X) F.card k x := by
  obtain ⟨u,hu,hy,hg⟩ := calibrated hk Fintype.card_pos hx hxn hp hr ha F.card
  exact ⟨_,(compile_all hw hk hu hp).more hy le_rfl,hg⟩

end
end Flagship.Grouping
