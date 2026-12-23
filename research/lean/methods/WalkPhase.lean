import WalkWindow

/-!
# The limiting curve for arbitrary exponential rank growth
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

theorem upper_eventually (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 c))
    (ht : 0 < t) (he : rate t < c) (hd : fraction t < d) :
    ∀ᶠ n in atTop, capacity (M n) (R n) / M n < d := by
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
    (ceiling_limit hm hr h he).eventually_lt_const hd] with n hn hk hl
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (price_upper hn hk ht) (Nat.cast_nonneg _)) hl

theorem lower_eventually (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 c))
    (ht : 0 < t) (he : c < rate t) (hd : d < fraction t) :
    ∀ᶠ n in atTop, d < threshold (M n) (R n) / M n := by
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
    (paying hm hr h he).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn hk hl
  exact hd.trans_le (available hn hk ht hl.le)

theorem curve (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (ht : 0 < t) (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 (rate t)))
    {A : ℕ → ℕ → ℝ} (hb : ∀ m r, 0 < m → 0 < r →
      threshold m r ≤ A m r ∧ A m r ≤ capacity m r) :
    Tendsto (fun n => A (M n) (R n) / M n) atTop (𝓝 (fraction t)) := by
  apply tendsto_order.2
  constructor
  · intro d hd
    have hd' : ∀ᶠ z in 𝓝[>] t, d < fraction z :=
      (fraction_cont t).continuousWithinAt.tendsto.eventually_const_lt hd
    obtain ⟨z,hz,hs⟩ := (hd'.and self_mem_nhdsWithin).exists
    have hs' : t < z := hs
    filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
      lower_eventually hm hr h (ht.trans hs') (rising ht.le hs') hz] with n hn hk hl
    exact hl.trans_le (div_le_div_of_nonneg_right (hb _ _ hn hk).1 (Nat.cast_nonneg _))
  intro d hd
  have hd' : ∀ᶠ z in 𝓝[<] t, fraction z < d :=
    (fraction_cont t).continuousWithinAt.tendsto.eventually_lt_const hd
  have h₀ : ∀ᶠ z in 𝓝[<] t, 0 < z :=
    nhdsWithin_le_nhds (Ioi_mem_nhds ht)
  obtain ⟨z,hz,h₁,h₂⟩ := (hd'.and (h₀.and self_mem_nhdsWithin)).exists
  filter_upwards [hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0,
    upper_eventually hm hr h h₁ (rising h₁.le h₂) hz] with n hn hk hl
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hb _ _ hn hk).2 (Nat.cast_nonneg _)) hl

theorem limit (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (ht : 0 < t) (h : Tendsto (fun n => log (R n) / M n) atTop (𝓝 (rate t))) :
    Tendsto (fun n => threshold (M n) (R n) / M n) atTop (𝓝 (fraction t)) ∧
    Tendsto (fun n => capacity (M n) (R n) / M n) atTop (𝓝 (fraction t)) :=
  ⟨curve hm hr ht h (A:=threshold) (fun _ _ hm hr => ⟨le_rfl,below hm hr⟩),
   curve hm hr ht h (A:=capacity) (fun _ _ hm hr => ⟨below hm hr,le_rfl⟩)⟩

end
end Flagship.Containers.Routing.Half.Walk
