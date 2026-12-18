import BistarWindow

/-!
# The high-degree constant for partitions in the joint limit
-/
namespace Flagship.Binary.Stars.Repetition
open Finset Function Rate Multiplicity
open scoped Classical
noncomputable section
variable {n m k b t u s r i j : ℕ} {G : CNF n} {A : Assignment n}
variable {F : Fin i → CNF (t*b)} {H : Fin j → CNF (u*b)}
local notation "place" => Multiplicity.pos
open Filter Topology Real

theorem rate_limits :
    Tendsto lowerRate atTop (𝓝 (2/log 3)) ∧ Tendsto upperRate atTop (𝓝 (2/log 3)) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := third_pos
  constructor
  · have h₁ := tendsto_const_nhds (x:=log 3) |>.add (h.const_div_atTop (log 3+2))
    have h₂ := (tendsto_const_nhds (x:=(2:ℝ))).div h₁ (by rw [add_zero];exact hh.ne')
    rw [add_zero] at h₂
    exact h₂
  have h₁ := tendsto_const_nhds (x:=log 3) |>.sub (h.const_div_atTop (log 3))
  have h₂ := (tendsto_const_nhds (x:=(2:ℝ))).div h₁ (by rw [sub_zero];exact hh.ne')
  rw [sub_zero] at h₂
  exact h₂

theorem joint_limit (T B : ℕ → ℕ) (hb : Tendsto B atTop atTop)
    (ht : Tendsto (fun n => (T n:ℝ) / B n) atTop atTop) :
    Tendsto (fun n => achieved (T n) (B n)) atTop (𝓝 (2/log 3)) := by
  have h₁ := rate_limits.1.comp hb
  have h₂ := rate_limits.2.comp hb
  have h₃ : Tendsto (fun n => (B n:ℝ)/T n) atTop (𝓝 0) := by
    have eq : (fun n => (B n:ℝ)/T n) = (fun n => (T n:ℝ)/B n)⁻¹ := by ext; simp
    rw [eq]
    exact ht.inv_tendsto_atTop
  have he : ∀ᶠ n in atTop, 2 ≤ B n ∧ 0 < T n := by
    filter_upwards [hb.eventually (eventually_ge_atTop 2),ht.eventually
      (eventually_gt_atTop 0)] with n hn ht'
    refine ⟨hn,?_⟩
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ht'
  have h₄ := h₁.sub h₃
  rw [sub_zero] at h₄
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₄ h₂
    (he.mono fun _ hn => bottom_rate hn.1 hn.2)
    (he.mono fun _ hn => top_rate hn.1 hn.2)

end
end Flagship.Binary.Stars.Repetition
