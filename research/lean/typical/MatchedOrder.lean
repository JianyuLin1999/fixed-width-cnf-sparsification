import BudgetTransfer

/-!
# A two-sided order theorem uniform in every auxiliary budget

The lower bound holds on a random positive input, even after taking
a union and allowing relative error. The upper bound holds on each
signed input, with just a single exact piece.
-/
namespace Typical.Budget
open Filter Flagship.Projected Flagship.Grouping
open scoped Topology
noncomputable section
variable {k : ℕ} {a M p : ℕ → ℕ} {err : ℕ → ℝ} {d c : ℝ}

def below (k : ℕ) (c : ℝ) (a p : ℕ → ℕ) :=
  ∀ᶠ n in atTop, (p n:ℝ)*(1+extra n k (a n)) ≤ c*(n:ℝ)^k

theorem bounded (hc : c ≤ 1) (hb : below k c a p) : ∀ᶠ n in atTop, p n ≤ n^k := by
  filter_upwards [hb] with n h
  have hl := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (p n))
    (le_add_of_nonneg_right (extra_nonneg n k (a n)))
  exact_mod_cast hl.trans (h.trans (mul_le_of_le_one_left (by positivity) hc))

theorem uniform (hk : 1 ≤ k) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ M err, Profile.Lower k M err d → ∀ a p, below k c a p → fails k k M err a p := by
  have he : 0 < d/4 := by positivity
  obtain ⟨δ,hδ,hδ',hs⟩ := choose_fee k he
  have hf := fee_ge hδ hδ' k
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have hsl := slack_pos k
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  let c := min 1 (d/2*Real.log 2 / ((fee k δ + k)*slack k))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := min_le_left _ _
  have hc'' : c*((fee k δ+k)*slack k) ≤ d/2*Real.log 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨c,hc,hc',?_⟩
  intro M err h a p hb
  apply with_fee h hk le_rfl he hδ hδ' hs (bounded hc' hb)
  filter_upwards [hb,choose_size hk] with n h₁ h₂
  rw [same]
  have hx := extra_nonneg n k (a n)
  have ht : fee k δ + k*extra n k (a n) ≤ (1+extra n k (a n))*(fee k δ+k) := by
    linarith only [hkp,mul_nonneg hx hf]
  calc
    _ ≤ (p n:ℝ)*((1+extra n k (a n))*(fee k δ+k)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ c*(n:ℝ)^k*(fee k δ+k) := by rw [← mul_assoc]; gcongr
    _ = c*(fee k δ+k)*(n:ℝ)^k := by ring
    _ ≤ c*(fee k δ+k)*(slack k*n.choose k) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hc'' (Nat.cast_nonneg (α:=ℝ) (n.choose k))]

def Matched (k : ℕ) (M : ℕ → ℕ) (err : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ a p, below k c a p → fails k k M err a p) ∧
    (∀ n : ℕ, 0 < n → ∀ F : CNF (Fin n), Width F k → ∀ a,
      ∃ m, Realizes F k a m ∧ (m:ℝ)*(1+extra n k a) ≤ C*(n:ℝ)^k)

theorem matched (hk : 2 ≤ k) (hd : 0 < d) (h : Profile.Lower k M err d) :
    Matched k M err := by
  obtain ⟨c,hc,_,hc'⟩ := uniform (by omega : 1 ≤ k) hd
  refine ⟨c,denseConstant k,hc,by unfold denseConstant constant alphabet overhead; positivity,
    hc' M err h,?_⟩
  intro n hn F hw a
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simpa only [Fintype.card_fin] using dense hw hk a

end
end Typical.Budget
