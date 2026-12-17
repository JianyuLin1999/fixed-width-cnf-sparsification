import WindowUpper

/-!
# Exact solution of the first integer window

The inverse is explicit, including the flat portion at cost 1/4.
One-sided error assumptions include exact representation.
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Packing Filter Links Tables Ranks Profile
open scoped Classical Topology
noncomputable section
variable {b ρ Γ δ : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

theorem plateau_iff (b ρ : ℝ) : value b ρ = 1/4 ↔ demand b (floorX b) ≤ ρ := by
  have ht := (feasible_residual b ρ).1
  constructor
  · intro h
    rcases ht.eq_or_lt with he|he
    · rw [he]
      exact (feasible_residual _ _).2
    have hh : cap b*floorX b^2 < value b ρ :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he (floor_pos b).le (by decide)) (cap_pos _)
    rw [h,floor_value] at hh
    exact (lt_irrefl _ hh).elim
  intro h
  have he := le_antisymm ((inverse b (floorX b) ρ).mpr ⟨le_rfl,h⟩) ht
  rw [value,he,floor_value]

theorem one_value (hρ : 0 ≤ ρ) : value 1 ρ = 1/4 := by
  have hf : floorX 1 = 1 := by
    rw [floorX,mask,div_one,Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  have hl := (last_ge 1 zero_le_one le_rfl).antisymm (last_le 1 1)
  apply (plateau_iff _ _).mpr
  rw [hf,demand,hl.symm,need]
  linarith

theorem baseline (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ)
    (hlog : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 (Real.log 2))) :
    Lower 2 M err (1/4) := by
  have hd₀ : 0 ≤ δ := by obtain ⟨_,h,h'⟩ := he.exists; exact h.trans h'
  have heq : (1:ℝ)/4 = Real.exp (-(↑(2:ℕ):ℝ)*Real.log 2) := by
    rw [Nat.cast_ofNat,neg_mul,Real.exp_neg,two_mul,Real.exp_add,Real.exp_log (by norm_num)]
    norm_num
  rw [heq]
  exact fun _ h D => lower_variable (le_refl 2) log2_pos.le hd₀ hd h hlog D err (he.mono fun _ h => h.2)

theorem law (hb : 1 ≤ b) (hb' : b ≤ 2) (hρ : 0 ≤ ρ)
    (hM : ∀ᶠ n in atTop, 0 < M n) (hd : δ < 1)
    (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ)
    (hs : AtMost 2 b err) (hl : b = 2 ∨ AtLeast 2 b err)
    (hlog : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 (Real.log 2)))
    (hr : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 ρ)) :
    Sharp 2 M err (value b ρ) := by
  refine ⟨?_,upper hb hρ hM (he.mono fun _ h => h.1) hl hlog hr⟩
  rcases hb.eq_or_lt with rfl|h
  · rw [one_value hρ]
    exact baseline hd he hlog
  exact lower h hb' hs hρ hlog hr

theorem exact_law (hρ : 0 ≤ ρ) (hM : ∀ᶠ n in atTop, 0 < M n)
    (hlog : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 (Real.log 2)))
    (hr : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 ρ)) :
    Sharp 2 M (fun _ => 0) (value 2 ρ) :=
  law (by norm_num) le_rfl hρ hM (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)
    (fun _ _ => Eventually.of_forall fun _ => (Real.exp_pos _).le) (Or.inl rfl) hlog hr

theorem error_law (hb : 1 ≤ b) (hb' : b ≤ 2) (hρ : 0 ≤ ρ)
    (hM : ∀ᶠ n in atTop, 0 < M n) (hd : δ < 1)
    (he : ∀ᶠ n in atTop, 0 < err n ∧ err n ≤ δ)
    (hlim : ErrorLimit 2 err Γ) (hgap : gap 2 b = min Γ (shape 2 1))
    (hlog : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 (Real.log 2)))
    (hr : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 ρ)) :
    Sharp 2 M err (value b ρ) := by
  have htop : b ≤ boundary 2 := by rwa [boundary_two]
  obtain ⟨hs,hl⟩ := error_pair (le_refl 2) (he.mono fun _ h => h.1) hlim hb htop hgap
  rw [boundary_two] at hl
  exact law hb hb' hρ hM hd (he.mono fun _ h => ⟨h.1.le,h.2⟩) hs hl hlog hr

theorem above (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ)
    (hlog : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 (Real.log 2)))
    (hr : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop atTop) :
    Sharp 2 M err (1/4) := by
  refine ⟨baseline hd he hlog,?_⟩
  have hn : ∀ᶠ n : ℕ in atTop, n.choose 1 ≤ M n := by
    filter_upwards [hr.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with n hm hn
    rw [Nat.choose_one_right]
    exact Nat.cast_le.mp ((one_le_div (Nat.cast_pos.mpr hn)).mp hm)
  have h := whole 1 hn (he.mono fun _ h => h.1)
  norm_num [Links.ratio] at h
  exact h

end
end Typical.FirstWindow
